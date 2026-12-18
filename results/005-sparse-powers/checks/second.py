#!/usr/bin/env python3
"""Optional cross-check of the contract proofs with the Rust checker Nanoda.

Run through verify.py --second-check /path/to/lean-4.36.0. The input
objects come from the same fresh build as the primary audit.
"""
from __future__ import annotations
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess

TOOLS = '611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9'
ALLOWED = ['Classical.choice', 'Quot.sound', 'propext']


def require(ok, item):
    if not ok:
        raise ValueError(item)


def command(argv, cwd, env, out=None):
    run = subprocess.run(argv, cwd=cwd, env=env, stdout=out or subprocess.PIPE, stderr=subprocess.PIPE)
    if run.returncode:
        raise RuntimeError(f'{argv[0]} exit {run.returncode}, {run.stderr[-1500:]!r}')
    return (run.stdout or b'').decode().strip()


def inventory(src, names, commit):
    """Read the exported name table and require real theorem records with bodies."""
    table = {0: ''}
    found, axioms = set(), []
    sha = hashlib.sha256()
    prefix = []
    bad_body, bad_axiom = None, None
    total = 0
    with src.open('rb') as fh:
        for line in fh:
            sha.update(line)
            total += 1
            if bad_axiom is None or bad_body is None:
                require(len(prefix) < 100000, 'unexpectedly long control prefix')
                prefix.append(line)
            if b'"in":' in line:
                rec = json.loads(line)
                x = rec.get('str') or rec['num']
                name = str(x.get('str', x.get('i')))
                pre = table[x['pre']]
                require(rec['in'] not in table, 'duplicate name index')
                table[rec['in']] = pre+'.'+name if pre else name
            elif line.startswith(b'{"meta":'):
                metadata = json.loads(line)['meta']
                require(total == 1 and metadata['lean']['githash'] == commit and
                        metadata['format']['version'] == '3.1.0', 'unexpected export header')
            elif line.startswith(b'{"thm":'):
                rec = json.loads(line)
                thm = rec['thm']
                name = table[thm['name']]
                if name in names:
                    require(name not in found and isinstance(thm['value'], int), 'invalid '+name)
                    found.add(name)
                if bad_body is None:
                    # Keep a short export through the first theorem. Substitute its
                    # proposition for its proof. It should fail definitional equality.
                    thm['value'] = thm['type']
                    bad_body = b''.join(prefix[:-1])+json.dumps(rec).encode()+b'\n'
            elif line.startswith(b'{"axiom":'):
                ax = json.loads(line)['axiom']
                axioms.append(table[ax['name']])
                if bad_axiom is None:
                    bad_axiom = b''.join(prefix)
    require(found == set(names) and sorted(axioms) == ALLOWED, 'export inventory mismatch')
    print('Export', total, 'lines, SHA-256', sha.hexdigest(), flush=True)
    return bad_body, bad_axiom


def independent(toolchain, work, env, names, commit):
    toolchain = Path(toolchain).resolve()
    tools = toolchain/'bin'
    cwd = work/'cross-check'
    cwd.mkdir()
    require(command([tools/'lean','--githash'], cwd, env) == TOOLS, 'use the Lean 4.36.0 distribution')
    checker = tools/'nanoda_bin'
    version = command([checker,'--help'], cwd, env).splitlines()[0]
    require(version == 'nanoda_bin 0.4.17', 'unexpected checker version '+version)
    source = cwd/'claims.ndjson'
    with source.open('wb') as fh:
        export(toolchain, cwd, env, names, fh)
    bad_body, bad_axiom = inventory(source, names, commit)
    settings = dict(export_file_path=str(source), use_stdin=False, permitted_axioms=ALLOWED,
                    unpermitted_axiom_hard_error=True, unsafe_permit_all_axioms=False,
                    nat_extension=True, string_extension=True, pp_declars=[], pp_to_stdout=True,
                    print_success_message=True)
    config = cwd/'check.json'
    # The two small failure cases have their own prefixes. They do not
    # substitute for checking the whole, unchanged export.
    for sample, permitted, error in [(bad_body, ALLOWED, 'def_eq'), (bad_axiom, [], 'unpermitted axiom')]:
        altered = cwd/'control.ndjson'
        altered.write_bytes(sample)
        config.write_text(json.dumps(dict(settings, export_file_path=str(altered),
                                           permitted_axioms=permitted)))
        run = subprocess.run([checker, config], cwd=cwd, env=env, stdout=subprocess.PIPE,
                             stderr=subprocess.STDOUT)
        require(run.returncode != 0 and error in run.stdout.decode(), 'control failed '+error)
    config.write_text(json.dumps(settings))
    output = command([checker, config], cwd, dict(env, RAYON_NUM_THREADS='2'))
    require(re.search(r'Checked [1-9]\d* declarations with no errors', output), output[-600:])
    print(output, flush=True)
    print('PASS', version, 'on', len(names), 'statement proofs and both failure controls')
    return json.dumps(dict(lean_commit=commit, export_format='3.1.0', checker=version,
                           axioms=ALLOWED, proof_roots=names, result='pass',
                           rejected_controls=['type_as_proof','empty_axiom_allowlist']),
                      ensure_ascii=False, sort_keys=True, indent=2)+'\n'


def export(toolchain, cwd, env, names, fh):
    command([toolchain/'bin/leanexport', 'Contracts', '--', *names], cwd, env, fh)
