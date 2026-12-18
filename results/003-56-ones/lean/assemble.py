"""Build the mathematical proof, then join the kernel-checked local covers.

All generated proof terms use named theorems and closed natural numbers.
Changing an edge, a modulus or a child list changes a Lean type.
"""
from pathlib import Path
from functools import lru_cache
import sys, argparse
sys.path.insert(0, str(Path(__file__).resolve().parent))
import batch as b
import middle as m

CORE = {
    'Digits':['Middle'], 'Cyclic':['Digits'], 'Prices':['Cyclic'],
    'Arithmetic':['Digits'], 'Power':['Front'], 'Traversal':['Power'],
    'Bounds':['Arithmetic','Prices'], 'Cover':['Bounds','Traversal'],
    'Consequences':['Cover']
}
SIZES = dict(D=512,C=96,A=640,P=128,L=64)
PARENT = dict(D='C',C='B',A='A',P='H')
CHILD = dict(D='D',C='C',A='B',P='A',L='H')

def core(resume):
    for mod,deps in CORE.items():
        print(b.timestamp(),mod,b.hand(mod,deps,resume),flush=True)

def join(terms):
    if len(terms)==1:
        return terms[0]
    cut = len(terms)//2
    return '(join '+join(terms[:cut])+' '+join(terms[cut:])+')'

def groups(data):
    # One index lookup per child. The exact IDs below are conveniences for
    # generating imports. The Lean types control which proof can be used.
    index = {}
    for k,items in data.items():
        if k == 'B':
            index[k] = {x:i for i,(x,_) in enumerate(m.rows(data,k))}
        else:
            index[k] = {x:i for i,x in enumerate(items)}
    dataL = m.low(data)
    index['L'] = {x:i for i,x in enumerate(dataL)}

    def test(k,x):
        if k in b.SIZES:
            return 'F'+k+f'{index[k][x]//b.SIZES[k]:05d}'
        return 'M'+k+f'{index[k][x]//m.SIZES[k]:05d}'

    def link(k,x):
        return 'J'+k+f'{index[k][x]//SIZES[k]:05d}'

    def module(name,imports,lines):
        deps = ['Ones.Cover']+['OnesRun.'+k for k in sorted(imports)]
        src = ''.join('import '+k+'\n' for k in deps)+b.HEADER+''.join(lines)
        return name,src,deps

    def level(k):
        size = SIZES[k]
        entries = list((dataL if k=='L' else data[k]).items())
        for i in range(0,len(entries),size):
            lines,imports,intervals = [],set(),[]
            for x,xs in entries[i:i+size]:
                imports.add(test(k,x))
                parts = []
                for y in xs:
                    if k=='D':
                        imports.add(test('E',y))
                        pr = f'(fromE fE{y})'
                    elif k=='A' and not data['B'][y]:
                        imports.add(test('B',y))
                        pr = f'(fromB fB{y})'
                    else:
                        child = dict(L='P',P='A',A='C',C='D')[k]
                        imports.add(link(child,y))
                        pr = f'j{child}{y}'
                    parts.append('(enter '+pr+' ')
                proof = ''.join(parts)+f'(empty {CHILD[k]})'+')'*len(parts)
                if k=='L':
                    intervals.append(f'jL{x}')
                    lines.append(f'theorem jL{x} : Interval {x} {x+729} := '
                                 f'fromLow (a := {x}) (by decide) fL{x} {proof}\n')
                else:
                    lines.append(f'theorem j{k}{x} : Excluded {PARENT[k]} {x} := '
                                 f'from{k} f{k}{x} {proof}\n')
            if k=='L':
                stop = min(i+size,len(entries))
                lines.append(f'theorem range{i} : Interval {i*729} {stop*729} := '
                             +join(intervals)+'\n')
            yield module(link(k,entries[i][0]),imports,lines)

    def root():
        starts = list(range(0,len(dataL),SIZES['L']))
        return module('Root',{link('L',i*729) for i in starts},
                      ['theorem coverage : Interval 0 H := '
                       +join([f'range{i}' for i in starts])+'\n'])

    for k in SIZES:
        yield k,level(k)
    yield 'Root',iter([root()])

@lru_cache(None)
def object_hash(module):
    return b.digest(b.LIB / (module.replace('.','/')+'.olean'))

def compile_generated(task,resume):
    name,src,deps = task
    return b.generated(name,src,{d:object_hash(d) for d in deps},resume)

def main():
    p = argparse.ArgumentParser()
    p.add_argument('--jobs',type=int,default=4)
    p.add_argument('--resume',action='store_true')
    p.add_argument('--core-only',action='store_true')
    args = p.parse_args()
    b.initialize()
    core(args.resume)
    if args.core_only:
        return
    data = b.read_tree()
    for k,tasks in groups(data):
        print(b.timestamp(),'assembling',k,flush=True)
        jobs = min(args.jobs, 2 if k in ['P','L','Root'] else 8)
        b.parallel(tasks,lambda t:compile_generated(t,args.resume),jobs)
    deps = {d:object_hash(d) for d in ['Ones.Consequences','OnesRun.Root']}
    print('Main',b.compile_one('Ones.Main',b.ROOT/'Ones/Main.lean',b.ROOT,deps,args.resume),
          flush=True)

if __name__=='__main__':
    main()
