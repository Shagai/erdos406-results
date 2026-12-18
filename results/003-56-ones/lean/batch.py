"""Deterministic proof generator and restartable Lean kernel build.
Run from a *fresh* scratch directory for an untrusted replay. Never load
another person's compiled objects or resume files.
"""
from pathlib import Path
from concurrent.futures import ThreadPoolExecutor, wait, FIRST_COMPLETED
from hashlib import sha256
from datetime import datetime, timezone
import os, sys, time, subprocess, json, shutil, argparse

ROOT = Path(__file__).resolve().parent
LIB = Path.cwd() / 'lib'
GEN = Path.cwd() / 'OnesRun'
LEAN = shutil.which('lean')
OPTIONS = ['-s131072', '-j1', '-DwarningAsError=true']
COUNTS = dict(P=4096,A=91411,B=100026,C=7514,D=188043,E=643050)
STEPS = dict(P=1062882,A=70607251260,B=1596218129234820,C=1596218129234820,
             D=2486907845347849560,E=1812955819258582329240)
SIZES = dict(P=6,A=32,E=512)
VERSION = subprocess.check_output([LEAN, '--version'], text=True).strip()
if 'version 4.28.0,' not in VERSION:
    raise ValueError(VERSION)
os.environ['LEAN_PATH'] = os.pathsep.join([str(LIB),str(ROOT)])
HEADER = """namespace Ones
set_option maxHeartbeats 0
set_option maxRecDepth 200000
set_option Elab.async false
"""

def digest(p):
    return sha256(p.read_bytes()).hexdigest()

def timestamp():
    return datetime.now(timezone.utc).isoformat(timespec='seconds')

def read_tree():
    data = {k:{} for k in COUNTS}
    last = {}
    tree = Path('traversal.txt')
    if digest(tree) != '9c0d24ff43f71fa9e9286946078395575ad57865b58c1435b3b983c42600188b':
        raise ValueError('traversal SHA-256 mismatch')
    for row in tree.read_text().splitlines():
        if row.startswith('cap '):
            break
        k,v = row.split()
        x = int(v)
        if x in data[k] or not 0 <= x < STEPS[k]:
            raise ValueError(row)
        last[k] = x
        data[k][x] = []
        if k != 'P':
            parent = 'P' if k == 'A' else chr(ord(k)-1)
            a = last[parent]
            if x % STEPS[parent] != a:
                raise ValueError(row)
            data[parent][a].append(x)
    if {k:len(v) for k,v in data.items()} != COUNTS:
        raise ValueError('class counts')
    return data

def initialize():
    for p in (GEN,LIB/'OnesRun', LIB/'Ones', Path('records'), Path('logs')):
        p.mkdir(exist_ok=True, parents=True)

def compile_one(mod, src, base, dep, resume=False):
    out = LIB / (mod.replace('.','/')+'.olean')
    record = Path('records') / (mod+'.json')
    log = Path('logs') / (mod+'.txt')
    meta = dict(module=mod,source=digest(src),inputs=dep,lean=VERSION,options=OPTIONS)
    if resume and record.exists() and out.exists():
        old = json.loads(record.read_text())
        if all(old.get(k) == v for k,v in meta.items()) and old['object'] == digest(out):
            return 'cached'
    started = time.monotonic()
    meta['start'] = timestamp()
    with log.open('w') as f:
        result = subprocess.run([LEAN,*OPTIONS,'-o',str(out),str(src.relative_to(base))],
                                cwd=base,stdout=f,stderr=subprocess.STDOUT)
    if result.returncode or log.stat().st_size:
        raise RuntimeError(f'{mod} status {result.returncode} see {log}')
    meta.update(end=timestamp(),seconds=round(time.monotonic()-started,3),object=digest(out))
    tmp = record.with_suffix('.tmp')
    tmp.write_text(json.dumps(meta,sort_keys=True)+'\n')
    tmp.replace(record)
    return meta['seconds']

def hand(mod, imports, resume):
    path = ROOT / 'Ones' / (mod+'.lean')
    deps = {k:digest(LIB/'Ones'/(k+'.olean')) for k in imports}
    return compile_one('Ones.'+mod,path,ROOT,deps,resume)

def generated(mod, text, deps, resume):
    path = GEN / (mod+'.lean')
    if not path.exists() or path.read_text() != text:
        path.write_text(text)
    return compile_one('OnesRun.'+mod,path,Path.cwd(),deps,resume)

def parallel(tasks, run, jobs):
    tasks = iter(tasks)
    done = 0
    errors = 0
    with ThreadPoolExecutor(max_workers=jobs) as pool:
        queue = {}
        while True:
            while len(queue)<jobs:
                task = next(tasks,None)
                if task is None:
                    break
                queue[pool.submit(run,task)] = task[0]
            if not queue:
                break
            for future in wait(queue,return_when=FIRST_COMPLETED).done:
                mod = queue.pop(future)
                try:
                    secs = future.result()
                except Exception as ex:
                    print(timestamp(),mod,repr(ex),flush=True)
                    errors += 1
                    if errors >= jobs:
                        raise
                    continue
                done += 1
                if secs != 'cached' or done % 100 == 0:
                    print(timestamp(),mod,secs,done,flush=True)
    if errors:
        raise RuntimeError(f'{errors} failed tasks')
    print(timestamp(), 'finished',done,flush=True)

def front_tasks(data, stages):
    for k in stages:
        size = SIZES[k]
        label = dict(P='72',A='78',E='108')[k]
        rows = list(data[k].items())
        for i in range(0,len(rows),size):
            lines = ['import Ones.Front\n',HEADER]
            for a,children in rows[i:i+size]:
                args = '' if k=='E' else ' '+str(children)
                lines.append(f'theorem f{k}{a} : test{label} {a}{args} = true := by decide +kernel\n')
            yield f'F{k}{i//size:05d}', ''.join(lines)

def main():
    p = argparse.ArgumentParser()
    p.add_argument('--jobs',type=int,default=4)
    p.add_argument('--stages',default='APE')
    p.add_argument('--resume',action='store_true')
    args = p.parse_args()
    initialize()
    print(timestamp(),VERSION,'jobs',args.jobs,flush=True)
    data = read_tree()
    print(timestamp(),'Front',hand('Front',[],args.resume),flush=True)
    deps = {'Front':digest(LIB/'Ones/Front.olean')}
    parallel(front_tasks(data,args.stages),lambda t:generated(*t,deps,args.resume),args.jobs)

if __name__ == '__main__':
    main()
