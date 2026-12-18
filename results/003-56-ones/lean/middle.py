"""Kernel checks for the first period, the two phase tests and the 19-trit refinement."""
from pathlib import Path
import sys
sys.path.insert(0, str(Path(__file__).resolve().parent))
from batch import (HEADER, LIB, digest, generated, hand, initialize,
                   parallel, read_tree, timestamp)
import argparse

SIZES = dict(L=64,B=512,C=24,D=256)

def low(data):
    return {729*i:[] for i in range(1458)} if data is None else _low(data)

def _low(data):
    bins = low(None)
    for x in data['P']:
        bins[x//729*729].append(x)
    return bins

def rows(data,k):
    if k == 'L':
        return list(low(data).items())
    if k == 'B':
        return [(x,y) for x,y in data[k].items() if not y]
    return list(data[k].items())

def middle_tasks(data,stages='LBCD'):
    for k in stages:
        size = SIZES[k]
        items = rows(data,k)
        label = 'Low' if k == 'L' else k
        for i in range(0,len(items),size):
            lines = ['import Ones.Middle\n',HEADER]
            for x,y in items[i:i+size]:
                args = '' if k=='B' else ' '+str(y)
                lines.append(f'theorem f{k}{x} : test{label} {x}{args} = true := by decide +kernel\n')
            yield f'M{k}{i//size:05d}', ''.join(lines)

def main():
    p = argparse.ArgumentParser()
    p.add_argument('--jobs',type=int,default=4)
    p.add_argument('--stages',default='LBCD')
    p.add_argument('--resume',action='store_true')
    args = p.parse_args()
    initialize()
    data = read_tree()
    print(timestamp(),'Middle',hand('Middle',['Front'],args.resume),flush=True)
    deps = {k:digest(LIB/'Ones'/(k+'.olean')) for k in ['Front','Middle']}
    parallel(middle_tasks(data,args.stages),lambda t:generated(*t,deps,args.resume),args.jobs)

if __name__ == '__main__':
    main()
