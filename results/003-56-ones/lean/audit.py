"""Post-build audit. Use only fresh or locally generated objects."""
import argparse, hashlib, json, os, re, subprocess, sys
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parent))
import batch as b
import middle as m
import assemble as a

ALLOWED = {'propext','Classical.choice','Quot.sound'}
WANTED = dict(fL=1458, fP=4096, fA=91411, fB=92512, fC=7514, fD=188043,
              fE=643050, jD=188043, jC=7514, jA=91411, jP=4096, jL=1458)
PUBLIC = ['coverage','prefix_sum','fifty_six_ones','small_weight_iff','distinct_powers']
EXTRA = ['digit_at','word_eq_digits','clean_iff_digits','digits_sum','digits_ones','digits_iff']
BAD = re.compile(r'\b(sorry|sorryAx|admit|unsafe|axiom|native_decide|bv_decide|implemented_by|'
                 r'extern|run_tac|ofReduceBool|ofReduceNat|compilerOverride|reduceBool|reduceNat)\b|'
                 r'decide\s*\+native')

def require(condition,reason):
    if not condition:
        raise ValueError(reason)

def safe_source(path,text):
    # Additional hygiene only. The kernel and the transitive audit do the logical work.
    found = BAD.search(text)
    if found:
        raise ValueError(f'{path} : {found.group()}')
    if path.name != 'Reach.lean':
        require('run_cmd' not in text, path)

def execute(path,out=None):
    command = [b.LEAN,*b.OPTIONS]
    if out:
        command += ['-o',str(out)]
    p = subprocess.run(command+[path.name],cwd=path.parent,text=True,
                       stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
    if p.returncode:
        print(p.stdout[:2000],file=sys.stderr)
        raise ValueError(f'{path.name} status {p.returncode}')
    return p.stdout

def parse(report,names):
    got = {}
    for line in report.splitlines():
        match = re.fullmatch(r"'([\w.]+)' (?:does not depend on any axioms|depends on axioms: \[([^\]]*)\])",line)
        require(match is not None,line)
        name = match.group(1)
        axioms = set((match.group(2) or '').split(', '))-{''}
        require(name not in got and axioms <= ALLOWED, line)
        got[name] = axioms
    require(list(got)==names, 'audit root mismatch')
    return got

def printed(path,expected,target):
    src = b.ROOT/path
    names = re.findall(r'^#print axioms ([\w.]+)$',src.read_text(),re.M)
    require(names==expected,path)
    report = execute(src)
    got = parse(report,names)
    Path(target).write_text(report)
    print(b.timestamp(),target,len(got),'reports passed',flush=True)

def core_names():
    names = []
    for p in sorted((b.ROOT/'Ones').glob('*.lean'))+[b.ROOT/'Tests.lean']:
        if p.name=='Main.lean':
            continue
        stk=[]
        for line in p.read_text().splitlines():
            if line.startswith('namespace '):
                stk.append(line.split()[1])
            if line.startswith('end ') and line.split()[1]==stk[-1]:
                stk.pop()
            if line.startswith('theorem '):
                names.append('.'.join(stk+[line.split()[1]]))
    require(len(names)==125 and len(set(names))==125,'core theorem count')
    return names

def base():
    for p in b.ROOT.rglob('*.lean'):
        safe_source(p,p.read_text())
    require(execute(b.ROOT/'Tests.lean',b.LIB/'Tests.olean')=='','control output')
    printed('AuditCore.lean',core_names(),'core-axioms.txt')
    bad = "'Ones.example' depends on axioms: [propext, extraAssumption]"
    try:
        parse(bad,['Ones.example'])
    except ValueError:
        pass
    else:
        raise ValueError('allowlist failed its negative control')

def expected(data):
    def source(mod,imports):
        return 'Ones.'+mod,b.ROOT/'Ones'/(mod+'.lean'),None,imports
    yield source('Front',[])
    yield source('Middle',['Front'])
    for mod,imports in a.CORE.items():
        yield source(mod,imports)
    for mod,body in b.front_tasks(data,'APE'):
        yield 'OnesRun.'+mod,b.GEN/(mod+'.lean'),body,['Front']
    for mod,body in m.middle_tasks(data):
        yield 'OnesRun.'+mod,b.GEN/(mod+'.lean'),body,['Front','Middle']
    for _,tasks in a.groups(data):
        for mod,body,deps in tasks:
            yield 'OnesRun.'+mod,b.GEN/(mod+'.lean'),body,deps
    yield source('Main',['Ones.Consequences','OnesRun.Root'])

def ledger(data):
    checked, rows, sources = {}, [], []
    for mod,src,body,deps in expected(data):
        require(mod not in checked,mod)
        if body is not None:
            require(body.encode()==src.read_bytes(),f'generated source mismatch {mod}')
            safe_source(src,body)
        record = json.loads((Path('records')/(mod+'.json')).read_text())
        obj = b.LIB/(mod.replace('.','/')+'.olean')
        log = Path('logs')/(mod+'.txt')
        inputs = {d:checked[d if '.' in d else 'Ones.'+d] for d in deps}
        source_hash = b.digest(src)
        checked[mod] = b.digest(obj)
        require(record['module']==mod and record['source']==source_hash and
                record['object']==checked[mod] and record['inputs']==inputs and
                record['lean']==b.VERSION and record['options']==b.OPTIONS and
                log.stat().st_size==0,mod)
        rows.append(json.dumps(record,sort_keys=True))
        sources.append(f'{source_hash}  {mod.replace(".","/")}.lean')
    require(len(checked)==len(list(Path('records').glob('*.json'))),'record count mismatch')
    require(len(list(b.GEN.glob('*.lean')))==sum(n.startswith('OnesRun.') for n in checked),
            'unexpected generated file')
    Path('ledger.jsonl').write_text('\n'.join(rows)+'\n')
    Path('sources.sha256').write_text('\n'.join(sources)+'\n')
    print(b.timestamp(),'verified module records',len(checked),flush=True)

def contracts():
    src = b.ROOT/'Contract.lean'
    require(execute(src)=='','type contracts failed')
    lines = ['PASS four public type contracts']
    # Genuine kernel/elaboration failures rather than grepping for errors.
    # These do not test the truth or falsity of stronger mathematical statements.
    text=src.read_text()
    changed = [('threshold','56 ≤','57 ≤'), ('prefix','j < 19','j < 18'),
               ('cutoff','n > 8','n ≥ 8'), ('classification','≤ 55','≤ 54')]
    for label,orig,repl in changed:
        trial=Path.cwd()/'Altered.lean'
        require(orig in text,orig)
        trial.write_text(text.replace(orig,repl,1))
        p=subprocess.run([b.LEAN,*b.OPTIONS,trial.name],text=True,
                         stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
        require(p.returncode==1 and 'type mismatch' in p.stdout.lower(),
                f'expected type rejection {label} : {p.stdout[:600]}')
        lines.append(f'REJECT {label} ({orig} changed to {repl})')
    Path('contracts.txt').write_text('\n'.join(lines)+'\n')
    print(b.timestamp(),'contract controls passed',flush=True)

def full():
    ledger(b.read_tree())
    contracts()
    printed('Audit.lean',['Ones.'+n for n in PUBLIC],'axioms.txt')
    out = execute(b.ROOT/'Reach.lean')
    require(out==''.join(f'{k} {v}\n' for k,v in WANTED.items()),f'coverage dependencies {out}')
    Path('reachable.txt').write_text(out)
    print(b.timestamp(),'coverage tree reachability passed',flush=True)

def bridge():
    extra=os.environ.get('MATHLIB_LEAN_PATH')
    require(extra is not None,'set MATHLIB_LEAN_PATH to an existing Mathlib v4.28.0 search path')
    os.environ['LEAN_PATH'] += os.pathsep+extra
    for name in ('BridgeBase','Bridge'):
        path=b.ROOT/(name+'.lean')
        require(execute(path,b.LIB/(name+'.olean'))=='',name)
    printed('AuditBridge.lean',['Ones.'+n for n in EXTRA],'bridge-axioms.txt')

def main():
    p=argparse.ArgumentParser()
    p.add_argument('mode',choices=['core','full','bridge'])
    args=p.parse_args()
    if args.mode=='bridge':
        bridge()
        return
    base()
    if args.mode=='full':
        full()

if __name__=='__main__':
    main()
