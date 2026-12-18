#!/usr/bin/env python3
"""Cold package build, all-root audit, kernel replay and statement mutation tests."""
from __future__ import annotations

import argparse
from collections import Counter
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
SRC = HERE / 'lean'
CERT = HERE / 'certificates'
LIB = 'Ternary'
COMMIT = '611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9'
PROBES = 'TenthProbes'
ALLOWED = {'Classical.choice', 'propext', 'Quot.sound'}
MUTATIONS = [
    ('count', '41000', '40999'),
    ('series', '^10', '^9'),
    ('cover', 'y-x < 410', 'y-x < 409'),
    ('separated', '≤ 100', '≤ 99'),
    ('count', '!= 0', '== 1'),
    ('signed_count', '41000*W*K^10', '41000*K^10'),
    ('signed_count', 'u ≠ 0', 'u = 0'),
    ('signed_width', '< (W:ℤ)', '≤ (W:ℤ)'),
    ('signed_cover', '0 < W', '0 ≤ W'),
    ('edges', '2 * blocks n', 'blocks n'),
    ('shift_series', '0 < p', '0 ≤ p'),
    ('variable_shift', '410*W', '410'),
    ('runs_series', '41984000', '41983999'),
    ('runs_count', '41000*(2*K)^10', '41000*K^10')
]
FORBIDDEN = r'\b(?:axiom|sorry|admit|native_decide|unsafe|extern|implemented_by|run_cmd|run_tac|sorryAx|partial)\b'


def require(ok, detail):
    if not ok:
        raise ValueError(detail)


def digest(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()


def manifest(bootstrap):
    """Require all distributed inputs. Only explicit audit regeneration may bootstrap a seal."""
    path = HERE/'SHA256SUMS'
    if not path.exists():
        require(bootstrap, "Missing SHA256SUMS")
        print('No distribution manifest present. Checking the proof and its certificates only.')
        return
    require(path.is_file() and not path.is_symlink(), 'invalid checksum manifest')
    listed = set()
    for line in path.read_text().splitlines():
        expected, name = line.split('  ', 1)
        require(name == Path(name).as_posix() and not Path(name).is_absolute() and
                '..' not in Path(name).parts, name)
        p = HERE / name
        require(p.resolve().is_relative_to(HERE) and p.is_file() and not p.is_symlink(), name)
        require(name not in listed and expected == digest(p), 'manifest mismatch '+name)
        listed.add(name)
    core = {p.relative_to(HERE).as_posix() for folder in [HERE/'lean', HERE/'checks', CERT]
            for p in folder.rglob('*') if p.is_file() and not set(p.relative_to(HERE).parts).intersection({'.lake','__pycache__','.git'})}
    require((core | {'verify.py'}) <= listed, 'missing verification input in manifest')
    print(f'PASS {len(listed)} file hashes')


def call(argv, *, env=None, cwd=SRC, expect_failure=False):
    p = subprocess.run(argv, cwd=cwd, env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                       text=True, encoding='utf-8')
    if (p.returncode == 0) == expect_failure or p.returncode < 0:
        print(p.stdout[-5000:], file=sys.stderr)
        raise RuntimeError(f'unexpected exit {p.returncode} from {argv}')
    return p.stdout


def dependency_path(arg):
    # Never use an old build of this package. The caller can instead supply
    # an external, independently prepared set of dependency directories.
    if arg is not None:
        entries = [Path(p).resolve() for p in arg.split(os.pathsep) if p]
        print('External LEAN_PATH. Dependency source provenance is the caller’s responsibility.')
    else:
        pins = json.loads((SRC/'lake-manifest.json').read_text())['packages']
        for p in pins:
            base = SRC/'.lake/packages'/p['name']
            require((base/'.git').exists(), 'Missing dependency '+p['name']+'. See README.md.')
            rev = call(['git','rev-parse','HEAD'], cwd=base).strip()
            require(rev == p['rev'], 'dependency mismatch '+p['name'])
            require(not call(['git','status','--porcelain','-uno'], cwd=base).strip(),
                    'tracked edits in '+p['name'])
        raw = call(['lake','env','printenv','LEAN_PATH']).strip().splitlines()[-1]
        entries = [(SRC/p).resolve() for p in raw.split(os.pathsep) if p]
    old = (SRC/'.lake/build').resolve()
    paths = [str(p) for p in entries if p.is_dir() and not p.is_relative_to(old)]
    require(paths, 'empty dependency path')
    for p in paths:
        for n in (LIB, 'Contracts'):
            require(not (Path(p)/(n+'.olean')).exists() and not (Path(p)/n).exists(),
                    'external path shadows '+n)
    return paths


def source_order():
    files = {'.'.join(p.relative_to(SRC).with_suffix('').parts): p for p in SRC.rglob('*.lean')
             if '.lake' not in p.relative_to(SRC).parts}
    order = []
    pending = set()
    def visit(name):
        if name in order:
            return
        require(name not in pending, 'cyclic import '+name)
        pending.add(name)
        s = files[name].read_text()
        if name != 'Audit':
            require(not re.search(FORBIDDEN,s), 'review prohibited construct in '+name)
        for dep in re.findall(r'^import\s+([\w.]+)', s, re.M):
            if dep in files:
                visit(dep)
            else:
                require(dep.split('.')[0] in {'Mathlib','Lean','Matveev'}, 'unknown import '+dep)
        pending.remove(name)
        order.append(name)
    visit('Audit')
    require(set(order) == set(files) and 'Contracts' in order and LIB in order, 'unreviewed source file')
    return [(n,files[n]) for n in order]


def audit_report(text, modules):
    lines = text.strip().splitlines()
    kinds = {'ROOT','MODULE','COMPILER','LINK','CLOSURE','VERIFIED','PASS'}
    require(all(x and x.split()[0] in kinds for x in lines), 'unexpected audit output')
    groups = {k: sorted(x for x in lines if x.startswith(k+' ')) for k in kinds}
    for k in ('CLOSURE','VERIFIED','PASS'):
        require(len(groups[k]) == 1, k)
    mods = {x.split()[1]: int(x.split()[3]) for x in groups['MODULE']}
    require(set(mods) == set(modules), 'module inventory mismatch')
    roots, compiler = groups['ROOT'], groups['COMPILER']
    counts = Counter(x.split()[1] for x in roots+compiler)
    require(all(counts[k] == v for k,v in mods.items()), 'missing module declarations')
    names = set()
    for x in roots:
        _,mod,n,kind,ax = x.split()
        require(n not in names and kind != 'axiom', x)
        names.add(n)
        require(set(filter(None,ax.strip('[]').split(','))) <= ALLOWED, x)
    n = int(groups['CLOSURE'][0].split()[1])
    require(groups['VERIFIED'][0].startswith(f'VERIFIED {n} constants at trust 0,'), 'incomplete replay')
    require(groups['PASS'][0] == f'PASS {len(roots)} safe declarations in {len(mods)} modules', 'incomplete audit')
    # List order of the axiom set and quotient tags is immaterial.
    def canonical(m):
        return '['+', '.join(sorted(m[1].split(', ')))+']'
    closure = re.sub(r'\[([^]]+)\]', canonical, groups['CLOSURE'][0])
    inventory = [*groups['MODULE'],*roots,*compiler,*groups['LINK'],closure,*groups['VERIFIED'],*groups['PASS']]
    require(len(groups['LINK']) == 15,
            'incomplete proof-dependency checks')
    print(closure)
    print(groups['VERIFIED'][0])
    print(groups['PASS'][0])
    return '\n'.join(inventory)+'\n'


def diagnostics(lean, env, tmp):
    src = (SRC/'Contracts.lean').read_text()
    keys = re.findall(r'^theorem (\w+)', src, re.M)
    require(len(keys) == len(set(keys)) == 20, 'incomplete or repeated statement probes')
    checks = tmp/'Printed.lean'
    checks.write_text('import Contracts\n'+''.join(
        f'#print axioms {PROBES}.{k}\n' for k in sorted(keys)))
    def compile_file(p, fail=False):
        return call([*lean,'--root='+str(tmp),str(p)], env=env, expect_failure=fail)
    output = compile_file(checks)
    for k in keys:
        require(output.count("'"+PROBES+'.'+k+"'") == 1, 'missing #print axioms '+k)
    for group in re.findall(r'axioms:\s*\[([^]]*)\]',output):
        require(set(group.split(', ')) <= ALLOWED, 'unexpected axiom in '+group)
    print(f'PASS {len(keys)} independent statement probes and printed axiom reports')
    # Reapply a checked declaration to a changed type. Run a matching
    # positive control first. Type errors test the contract, not falsity.
    def trials(alter):
        lines = ['import Contracts','set_option linter.unusedVariables false','open '+PROBES]
        locations = []
        for key,old,new in MUTATIONS:
            before = src.split('theorem '+key+' ',1)[1].split(':=',1)[0].strip()
            require(old in before, 'stale mutation '+key)
            after = before.replace(old,new) if alter else before
            # State the entire original theorem as a type using ∀ binders.
            binds,sep,ty = after.partition(' :\n')
            if not sep:
                if after.startswith(':'):
                    binds,ty = '',after[1:]
                else:
                    m = re.search(r'\)\s*:\s+',after)
                    require(m is not None, key)
                    binds,ty = after[:m.start()+1],after[m.end():]
            ty = (('∀ '+binds.strip()+', ') if binds.strip() else '')+ty.strip()
            lines.append('example : '+' '.join(ty.split())+' := '+PROBES+'.'+key)
            locations.append(len(lines))
        checks = tmp/'Trials.lean'
        checks.write_text('\n'.join(lines)+'\n')
        out = compile_file(checks,alter)
        if alter:
            found = re.findall(r'Trials\.lean:(\d+):\d+: error(?:\([^)]*\))?:\s*([^\n]*)',out)
            require(sorted(int(n) for n,_ in found) == locations and
                    all('type mismatch' in msg.lower() for _,msg in found), out[:3000])
        else:
            require(not out.strip(),out)
    trials(False)
    trials(True)
    print(f'PASS rejected all {len(MUTATIONS)} altered statements by type mismatch')
    return output


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--deps',help='external dependency-only LEAN_PATH, no Lake calls')
    parser.add_argument('--emit',type=Path,help='write a fresh audit in a new directory for manual comparison')
    parser.add_argument('--second-check',type=Path,metavar='LEAN436_ROOT',
                        help='also recheck a fresh export of the contracts with Nanoda in Lean 4.36.0')
    parser.add_argument('--quick',action='store_true',help='verify file hashes and arithmetic only')
    args=parser.parse_args()
    if args.quick and (args.deps or args.emit or args.second_check):
        parser.error('--quick cannot be combined with proof options')
    manifest(bool(args.emit))
    if args.quick:
        print(call([sys.executable,'-B','checks/arithmetic.py'],cwd=HERE).strip())
        print('Quick check completed. Proof replay requires a full run.')
        return
    git = call(['lean','--githash']).strip()
    require(git == COMMIT,'incorrect Lean compiler '+git)
    print(call(['lean','--version']).strip())
    pins=dependency_path(args.deps)
    order=source_order()
    with TemporaryDirectory(prefix='digits-proof-') as d:
        tmp=Path(d).resolve()
        out=tmp/'objects'
        out.mkdir()
        env=dict(os.environ, LEAN_PATH=os.pathsep.join([str(out),*pins]), LEAN_NUM_THREADS='2')
        lean=['lean','-t0','-j2','-DwarningAsError=true']
        for name,src in order:
            print('Checking '+name,flush=True)
            dest=(out/src.relative_to(SRC)).with_suffix('.olean')
            dest.parent.mkdir(parents=True,exist_ok=True)
            result=call([*lean,'-o',str(dest),str(src.relative_to(SRC))], env=env)
            if name != 'Audit':
                require(not result.strip(),result[:2000])
        log=audit_report(result,[n for n,_ in order if n!='Audit'])
        reports={'audit.txt': log, 'printed-axioms.txt': diagnostics(lean,env,tmp)}
        if args.second_check:
            import runpy
            check = runpy.run_path(str(HERE/'checks/second.py'))['independent']
            roots = sorted(PROBES+'.'+k for k in re.findall(r'^theorem (\w+)',
                           (SRC/'Contracts.lean').read_text(), re.M))
            reports['secondary.json'] = check(args.second_check,tmp,env,roots,COMMIT)
    if args.emit:
        args.emit.mkdir(parents=True,exist_ok=False)
    for k,v in reports.items():
        if args.emit:
            (args.emit/k).write_text(v)
        else:
            require((CERT/k).read_text()==v, 'changed audit record '+k)
    if not args.emit:
        print('PASS cold audit matches',len(reports),'distributed reports')
    print(call([sys.executable,'-B', 'checks/arithmetic.py'],cwd=HERE).strip())


if __name__ == '__main__':
    main()
