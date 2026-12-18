#!/usr/bin/env python3
"""Cold package build, all-root audit, kernel replay and statement mutation tests."""
from __future__ import annotations

import argparse
import runpy
from types import SimpleNamespace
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
LIB = 'Cantor'
COMMIT = 'dc2533473114eb8656439ff2b9335209784aa640'
PROBES = 'VIIProbes'
ALLOWED = {'Classical.choice', 'propext', 'Quot.sound'}
MUTATIONS = [
    ('digits', '[0,1]', '[0,2]'),
    ('root', '1512876396864', '1512876396866'),
    ('maximum', 'DistanceRate 2 1 t', 'DistanceRate 3 1 t'),
    ('affine', 'a ≠ b', 'a = b'),
    ('uniform', '≤ exponent t', '< exponent t'),
    ('cylinders', '2^M', '2^(M-1)'),
    ('attaining', '3^(3*q)', '3^(2*q)'),
    ('oddFamily', '0 < q', '0 ≤ q'),
    ('levels', 'd ≤ (Levels', 'd ≥ (Levels'),
    ('many', '2^(d-1) < S.card', '2^(d-1) ≤ S.card'),
    ('threeVisits', '3 ≤ S.card', '2 ≤ S.card'),
    ('estimate', '4*J', '5*J'),
    ('limiting', 'dimH exceptional = exponent (Real.sqrt 2)', 'dimH exceptional = exponent (Real.sqrt 3)'),
    ('triples', 'N ≤ 2*3^n', 'N ≤ 3*3^n'),
    ('patterns', 'N ≤ 3^n', 'N ≤ 4^n'),
    ('progression', '0 < k', '0 ≤ k'),
    ('ratios', '0 < k', '0 ≤ k'),
    ('complement','2*z+1','2*z+2'),
    ('signed','f.slope ≠ -g.slope','f.slope = -g.slope'),
    ('units','(exponent s)','(exponent t)'),
    ('infinite','(Form.slope \'\' S).Infinite','S.Infinite'),
    ('infiniteAttained','dimH (intersection infiniteExample) =','dimH (intersection infiniteExample) <'),
    ('calibrated','376850633899','376850633898'),
    ('rounded','376850633899','376850633898'),
    ('margin','37618/100000','37617/100000'),
    ('offRatio','l ≠ 3*k','l = 3*k'),
    ('strictDim','37618/100000','37617/100000'),
    ('strictFinite','1/1350','1/1349'),
    ('strictStarts','depth a b ≠ 3','depth a b = 3'),
    ('knownShifts','e+8','e+10'),
    ('signedException','37618/100000','37617/100000'),
    ('powerAffine','h.slope = 4^c','h.slope = 4^b'),
    ('pricedTree','4003/4000','4004/4000'),
    ('powerScales','N ≤ 2*3^n','N ≤ 3*3^n'),
    ('allShifts','37618:ℝ','37617:ℝ'),
    ('extraGap','Block X (2*k)','Block X (4*k)'),
    ('fourForms','4 ≤ S.card','3 ≤ S.card'),
    ('fourth','4 ≤ S.card','3 ≤ S.card'),
    ('orbitScales','N ≤ 2*3^n','N ≤ 3*3^n'),
    ('multipliers','x ≠ 0','x = 0'),
    ('dyadic','f < g','f ≤ g'),
    ('sextic','t^6','t^7'),
    ('component','Clean (256*x)','Clean (64*x)'),
    ('recurrence','n-5','n-4'),
    ('orbitSpacing','486','488'),
    ('orbitExact','n-5','n-6'),
    ('orbitSpecial','x ≠ 0','x = 0'),
    ('multiple','486','972'),
    ('special','228391397608','228391397607'),
    ('coupling','l = s+r','l = s+r+1'),
    ('cubic','t^3','t^4'),
    ('fourBound','4 ≤ S.card','3 ≤ S.card'),
    ('exactFourth','4 ≤ S.card','3 ≤ S.card'),
    ('shortExample','13*x','16*x'),
    ('fourScales','N ≤ 2*3^n','N ≤ 4*3^n'),
    ('fourShifts','x ≠ 0','x = 0'),
    ('fourPowers','347934471317','347934471316'),
    ('fourDyadic','g < h','g ≤ h'),
    ('thirdDistance','k ≠ r+r','k ≠ r+r+1'),
    ('repeatedLevel','357/250','356/250'),
    ('bounds56','j ≤ 5','j ≤ 6'),
    ('exactFifth','5 ≤ S.card','4 ≤ S.card'),
    ('exactSixth','324564760871','324564760870'),
    ('multiScales','2*3^n','4*3^n'),
    ('multiShifts','x ≠ 0','x = 0'),
    ('multiPowers','2^(e+s)','3^(e+s)'),
    ('multiDyadic','j+1 ≤ S.card','j ≤ S.card'),
    ('explicitConstant','j ≤ 5','j ≤ 6'),
    ('separatedScales','N ≤ 2*3^n','N ≤ 3*3^n'),
    ('separatedInterval','0 ∈ S','0 ∉ S'),
    ('separatedPowers','2^(e+s)','3^(e+s)'),
    ('timeRectangle','e ≡ f','e ≡ s'),
    ('residueProduct','≤ 2^m','≤ 1^m'),
    ('singleClass','≤ 1','≤ 0'),
    ('refined','N ≤ 2*3^(m+n)','N ≤ 2*3^(m+n+1)'),
    ('sixResidues','121400','121399')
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
    fixed = {'paper/reading_guide.py','paper/reading-guide.pdf','certificates/independent.json',
             'certificates/products.json','certificates/lifts.json','checks/clients.py',
             'checks/combined-statements.txt','checks/product_check.py','checks/generate.py',
             'checks/source.py','checks/independent.py','verify.py','README.md','AI_DISCLOSURE.md','VERIFICATION.md','LICENSE',
             'paper/paper.tex','paper/style.tex','paper/build.py','paper/cantor-intersections.pdf',
             'certificates/controls.json','certificates/printed-axioms.txt','certificates/audit.txt',
             'certificates/dependencies.json','certificates/dependency-build.txt',
             'certificates/threshold.json','certificates/saving.json','certificates/finite.json',
             'certificates/component.json','checks/component.py',
             'certificates/paired.json','checks/paired.py',
             'certificates/residues.json','checks/residues.py',
             'certificates/audit-cache.txt','certificates/RUN.md'}
    core |= {p.relative_to(HERE).as_posix() for p in (HERE/'paper').glob('*.tex')}
    require((core | fixed) <= listed, 'missing input in manifest')
    print(f'PASS {len(listed)} file hashes')


def call(argv, *, env=None, cwd=SRC, expect_failure=False):
    p = subprocess.run(argv, cwd=cwd, env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                       text=True, encoding='utf-8')
    if (p.returncode == 0) == expect_failure or p.returncode < 0:
        print(p.stdout if len(p.stdout)<5000 else p.stdout[:2000]+'\n...\n'+p.stdout[-3000:], file=sys.stderr)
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
        for n in {LIB, 'Erdos406Lab', *(f.stem for f in SRC.glob('*.lean'))}:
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
                require(dep.split('.')[0] in {'Mathlib','Lean'}, 'unknown import '+dep)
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
    require(all(len(x.split()) == 4 and x.split()[3] in {'unsafe','partial'} for x in compiler),
            'unrecognized compiler helper')
    require(len(mods)==len(groups['MODULE']),'unexpected repeated module')
    require(roots and len(compiler)==len(set(compiler)), 'empty or repeated declaration inventory')
    for line in compiler:
        _,module,helper,status = line.split()
        require(status=='unsafe' and helper.endswith(('._cstage1','._cstage2')), line)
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
    require(len(set(groups['LINK'])) == len(groups['LINK']) == 449,
            'incomplete proof-dependency checks')
    require(len(mods)==93 and len(roots)==1568 and len(compiler)==86, 'incorrect audit size')
    require(sum(r.split()[3]=='theorem' for r in roots)==1287,'incorrect theorem count')
    print(closure)
    print(groups['VERIFIED'][0])
    print(groups['PASS'][0])
    return '\n'.join(inventory)+'\n'


def base_diagnostics(lean, env, tmp):
    src = (SRC/'Contracts.lean').read_text()
    keys = re.findall(r'^theorem (\w+)', src, re.M)
    require(len(keys) == len(set(keys)) == len(MUTATIONS) and set(keys)=={m[0] for m in MUTATIONS}, 'incomplete or repeated statement probes')
    checks = tmp/'Printed.lean'
    checks.write_text('import Contracts\n'+''.join(
        f'#print axioms {PROBES}.{k}\n' for k in sorted(keys)))
    def compile_file(p, fail=False):
        return call([*lean,'--root='+str(tmp),str(p)], env=env, expect_failure=fail)
    output = compile_file(checks)
    require(len(output.splitlines()) == len(keys), 'unexpected printed audit length')
    for k, line in zip(sorted(keys), output.splitlines()):
        m = re.fullmatch(re.escape("'"+PROBES+'.'+k+"' depends on axioms: ") + r'\[([^]]*)\]',line)
        require(m and set(m[1].split(', ')) == ALLOWED, 'unexpected printed report '+line)
    print(f'PASS {len(keys)} statement probes and printed axiom reports')
    # Reapply a checked declaration to a changed type. Run a matching
    # positive control first. Type errors test the contract, not falsity.
    def trials(alter):
        lines = ['import Contracts','set_option linter.unusedVariables false','open '+PROBES] + ['open TritCantor Erdos406Lab.Pressure Finset','open scoped Classical ENNReal Topology']
        locations = []
        for key,old,new in MUTATIONS:
            before = src.split('theorem '+key+' ',1)[1].split(':=',1)[0].strip()
            require(before.count(old) == 1, 'stale mutation '+key)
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
    controls={'matches':len(MUTATIONS),'mutations':[dict(theorem=k, original=old, replacement=new,
        altered='type mismatch') for k,old,new in MUTATIONS]}
    return output,json.dumps(controls,ensure_ascii=False,indent=2)+'\n'


def diagnostics(lean, env, tmp):
    base, controls = base_diagnostics(lean, env, tmp)
    clients = runpy.run_path(str(HERE/'checks/clients.py'))
    v = SimpleNamespace(require=require, call=call)
    names = [*clients['CHANGES'], 'CombinedBound.adic', 'CombinedBound.digits',
             *clients['STRICT_CHANGES']]
    require(len(set(names))==len(names)==20, 'extra client inventory')
    checks = tmp/'PrintedExtra.lean'
    checks.write_text('import Maximum\nimport Readback\nimport CombinedBound\nimport Strict\n'+
                      ''.join('#print axioms '+n+'\n' for n in names))
    extra = call([*lean,'--root='+str(tmp),str(checks)],env=env)
    require(len(extra.splitlines())==len(names), 'extra printed reports')
    for n,line in zip(names,extra.splitlines()):
        require(line=="'"+n+"' depends on axioms: [propext, Classical.choice, Quot.sound]", line)
    more = clients['trials'](v,tmp,env,lean,list(clients['CHANGES']))
    both = clients['bound_tests'](v,env,tmp,lean)
    strict = clients['strict_tests'](v,env,tmp,lean)
    tests = json.loads(controls)
    additional = json.loads(more)
    total = tests['matches']+additional['matches']+len(both)+len(strict)
    require(total==117 and len((base+extra).splitlines())==96, 'control totals')
    print('PASS 96 printed axiom reports and 117 changed types rejected by type mismatch')
    record = dict(matches=total, core=tests, further=additional, combined=both, strict=strict)
    return base+extra, json.dumps(record,indent=2,ensure_ascii=False)+'\n'


def numerical():
    meta = json.loads((CERT/'dependencies.json').read_text())
    pins = json.loads((SRC/'lake-manifest.json').read_text())['packages']
    require(meta['lean_githash']==COMMIT and
            meta['manifest_sha256']==digest(SRC/'lake-manifest.json'), 'build record differs')
    require(len(pins)==len(meta['dependency_sources'])==8 and
            [(p['name'],p['rev'],p['url']) for p in pins] ==
            [(p['name'],p['rev'],p['url']) for p in meta['dependency_sources']],
            'inconsistent recorded revisions')
    require((SRC/'lean-toolchain').read_text().strip()=='leanprover/lean4:v4.12.0',
            'unexpected Lean toolchain')
    print('PASS compiler pin and eight recorded Git revisions')
    for key in ('threshold','saving','finite','component','paired','residues'):
        value = call([sys.executable,'-IB','checks/'+key+'.py'], cwd=HERE)
        require(value==(CERT/(key+'.json')).read_text(), 'changed certificate '+key)
        print('PASS exact controls for '+key)
    alt=call([sys.executable,'-IB','checks/envelope.py'],cwd=HERE)
    require(json.loads(alt)==json.loads((CERT/'threshold.json').read_text())['rows'],
            'two leaf-bound enumerators disagree')
    rows=json.loads(alt)
    bounds=[max(row[-1][i] for row in rows if row[1]>i) for i in range(89)]
    require(len(rows)==128 and sum(map(lambda x:len(x[-1]),rows))==3330 and
            bounds==json.loads((CERT/'threshold.json').read_text())['by_levels']
            and max(bounds)==180, 'unexpected envelope coverage')
    print('PASS all 3330 leaf bounds via exhaustive price search')
    print(call([sys.executable,'-IB','checks/generate.py'],cwd=HERE).strip())
    for key,record in [('independent','independent'), ('product_check','products')]:
        result=call([sys.executable,'-IB','checks/'+key+'.py'],cwd=HERE)
        require(result==(CERT/(record+'.json')).read_text(), 'changed certificate '+record)
        print('PASS '+key+' matches '+record+'.json')


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--deps',help='external dependency-only LEAN_PATH, no Lake calls')
    parser.add_argument('--emit',type=Path,help='write a fresh audit in a new directory for manual comparison')
    parser.add_argument('--quick',action='store_true',help='verify file hashes and arithmetic only')
    args=parser.parse_args()
    if args.quick and (args.deps or args.emit):
        parser.error('--quick cannot be combined with proof options')
    manifest(bool(args.emit))
    if args.quick:
        numerical()
        print('Quick check completed. Proof replay requires a full run.')
        return
    git = call(['lean','--githash']).strip()
    require(git == COMMIT,'incorrect Lean compiler '+git)
    print(call(['lean','--version']).strip())
    pins=dependency_path(args.deps)
    order=source_order()
    with TemporaryDirectory(prefix='cantor-proof-') as d:
        tmp=Path(d).resolve()
        out=tmp/'objects'
        out.mkdir()
        env=dict(os.environ, LEAN_PATH=os.pathsep.join([str(out),*pins]), LEAN_NUM_THREADS='2')
        env.pop('LEAN_SRC_PATH',None)
        lean=['lean','-s','65536','-t0','-j2','-DwarningAsError=true']
        for name,src in order:
            print('Checking '+name,flush=True)
            dest=(out/src.relative_to(SRC)).with_suffix('.olean')
            dest.parent.mkdir(parents=True,exist_ok=True)
            result=call([*lean,'-o',str(dest),str(src.relative_to(SRC))], env=env)
            if name != 'Audit':
                expected = re.findall(r'^#print axioms ([\w.]+)$',src.read_text(),re.M)
                require(result.splitlines()==["'"+n+"' depends on axioms: [propext, Classical.choice, Quot.sound]"
                                               for n in expected], result[:2000])
        log=audit_report(result,[n for n,_ in order if n!='Audit'])
        printed, controls = diagnostics(lean,env,tmp)
        reports={'audit.txt': log, 'printed-axioms.txt': printed, 'controls.json': controls}
    numerical()
    if args.emit:
        args.emit.mkdir(parents=True,exist_ok=False)
    for k,v in reports.items():
        if args.emit:
            (args.emit/k).write_text(v)
        elif k=='audit.txt':
            candidates={name:(CERT/name).read_text() for name in ('audit.txt','audit-cache.txt')}
            matches=[name for name,s in candidates.items() if s==v]
            require(len(matches)==1,'audit differs from both recorded builds. Inspect --emit output separately.')
            print('PASS exact match to '+matches[0])
        else:
            require((CERT/k).read_text()==v, 'changed audit record '+k)
    if not args.emit:
        print('PASS cold audit matches',len(reports),'distributed reports')
    else:
        print('PASS generated',len(reports),'fresh reports')


if __name__ == '__main__':
    main()
