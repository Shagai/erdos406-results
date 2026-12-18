#!/usr/bin/env python3
"""Optional cross-check of the contract proofs using Lean 4.36.0.

Run through verify.py --second-check /path/to/lean-4.36.0. The input
objects come from the same fresh build as the primary audit.
"""
from __future__ import annotations
import hashlib
import json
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
    bad_body = None
    total = 0
    with src.open('rb') as fh:
        for line in fh:
            sha.update(line)
            total += 1
            if bad_body is None:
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
    require(found == set(names) and sorted(axioms) == ALLOWED, 'export inventory mismatch')
    print('Export', total, 'lines, SHA-256', sha.hexdigest(), flush=True)
    return bad_body


def independent(toolchain, work, env, names, commit):
    toolchain = Path(toolchain).resolve()
    tools = toolchain/'bin'
    cwd = work/'cross-check'
    cwd.mkdir()
    require(command([tools/'lean','--githash'], cwd, env) == TOOLS, 'use the Lean 4.36.0 distribution')
    checker = tools/'leanchecker'
    source = cwd/'claims.ndjson'
    with source.open('wb') as fh:
        export(toolchain, cwd, env, names, fh)
    bad = inventory(source, names, commit)
    control = cwd/'invalid.ndjson'
    control.write_bytes(bad)
    trial = subprocess.run([checker, '--from-export', control], cwd=cwd, env=env,
                           stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    require(trial.returncode != 0 and b'declaration type mismatch' in trial.stdout, 'bad control')
    result = command([checker, '--from-export', source], cwd, env)
    require(result == 'Lean default kernel accepts the solution', 'unexpected result '+result)
    print('PASS Lean 4.36.0 kernel on', len(names), 'exported statement proofs and a failure control')
    return json.dumps(dict(lean_commit=commit, export_format='3.1.0', checker='leanchecker',
                           checker_commit=TOOLS, axioms=ALLOWED, proof_roots=names,
                           result='pass', rejected_controls=['type_as_proof']),
                      ensure_ascii=False, sort_keys=True, indent=2)+'\n'


# A compatibility adapter, used only in the temporary verification directory.
# Source input: LeanExport/Basic.lean, Lean 4.36.0 (Lean FRO, LLC,
# Henrik Böving, Apache-2.0). Keep its copyright and license header.
# The edits change version-specific APIs and supply a Contracts-only main.
def backport(src):
    if hashlib.sha256(src).hexdigest()!='2e839d4ac1ef1992cfe09c489a97928ad8f8eaea3925bc76b511c6bf85e1b8aa':
        raise ValueError('unexpected Lean export source')
    s=src.decode().replace('\nmodule\n','\n').replace('\nprelude\n','\n').replace('\npublic ','\n')
    s=s.replace('open Std (HashMap)','')
    s=re.sub(r'\bHashMap\b','Std.HashMap',s).replace('Std.Data.Std.HashMap','Std.Data.HashMap')
    s=s.replace('emptyWithCapacity','empty').replace('10000000','500000')
    s=s.replace('recursorMap.get?', 'recursorMap.find?')
    s=s[:s.index('recursorMap.alter')] + '''recursorMap.insert indName
          (((recursorMap.find? indName).getD {}).insert recVal.name)
''' + s[s.index('  modify fun st => { st with\n    exportMData'):]
    s=s.replace('letE _ d v b _ =>\n    -- Normalize','letE n d v b _ =>\n    -- Normalize')
    s=s.replace('e.updateLet! (← removeMData d)', 'Expr.letE n (← removeMData d)')
    s=s.replace('String.ofList','String.mk')
    for x in ['nameIdxs','(← us.mapM dumpLevel)','(← recursorVal.rules.mapM dumpRecRule)','inductiveValsJson','ctorValsJson','recursorValsJson']:
        s=s.replace(x+'.toJson','(toJson '+x+')')
    s=s.replace('("name", "lean4export")','("name", "lean4export-4.12-adaptation")')
    return s

def export(toolchain, cwd, env, names, fh):
    s=backport((toolchain/'src/lean/LeanExport/Basic.lean').read_bytes())
    s='/- Modified for the Lean 4.12 APIs and a Contracts entry point. -/\n'+s
    s+=r"""
def main (args : List String) : IO Unit := do
  Lean.initSearchPath (← Lean.findSysroot)
  let env ← Lean.importModules #[{module := `Contracts}] {}
  LeanExport.dumpEnv env (some (args.map fun x => x.toName))
"""
    src=cwd/'Export412.lean'
    src.write_text(s)
    lean=Path(command(['lean','--print-prefix'],Path(__file__).resolve().parents[1]/'lean',env))/'bin/lean'
    command([lean, '-DwarningAsError=true', '--run', src, *names], cwd, env, fh)
