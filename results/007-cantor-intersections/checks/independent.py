#!/usr/bin/env python3
"""Start from all sparse words. Match each to its position on the orbit.
This implementation never calls the generator or a Lean routine.
"""
from hashlib import sha256
from math import comb
from pathlib import Path
import json
import re

ROOT=Path(__file__).resolve().parents[1]
L=39
Q=3**L
P=2*3**(L-1)


def need(condition,msg):
    if not condition:
        raise ValueError(msg)


def words(start=6,bits=(0,)):
    yield bits
    for i in range(start,L):
        yield from words(i+6,bits+(i,))


def match(y):
    # Work with base 2 and the full even time period. Start at the
    # supplied integer y. Resolve the congruence separately for each word.
    a=0
    width=2*3**5
    for depth in range(7,L+1):
        modulus=3**depth
        ok=[a+width*j for j in (0,1,2)
            if pow(2,a+width*j,modulus)==y%modulus]
        need(len(ok)==1,(y,depth,ok))
        a=ok[0]
        width*=3
    need(width==P and pow(2,a,Q)==y and a%486==0,(a,y))
    return a


def isclean(x):
    while x:
        x,r=divmod(x,3)
        if r==2:
            return False
    return True


def compute():
    pairs={}
    hist={}
    for ones in words():
        y=sum(3**i for i in ones)
        need(y<Q and all(isclean(m*y) for m in (1,4,256)),ones)
        e=match(y)
        need(e not in pairs,e)
        pairs[e]=dict(exponent=e,residue=y,support=ones)
        hist[len(ones)-1]=hist.get(len(ones)-1,0)+1
    # After fixing the trit at position 0, subtract five skipped sites
    # between successive chosen positions of the remaining 33-trit word.
    expected={k:comb(33-5*(k-1),k) for k in range(7)}
    need(hist==expected and sum(expected.values())==6558,(hist,expected))
    times=sorted(pairs)
    source=(ROOT/'lean/SpacingTable.lean').read_text()
    checks=re.findall(r'checked 38 79375496319 (\d+) (\d+) \[([0-9, \n]+)\]',source)
    listed=[]
    prev=0
    for l,h,chunk in checks:
        block=list(map(int,chunk.split(',')))
        need(prev==int(l)==block[0] and block[-1]<int(h),block[0])
        listed.extend(2*x for x in block)
        prev=int(h)
    need(prev==P//2 and times==listed,'Lean table differs')
    diffs=sorted((b-a,a,b%P) for a,b in zip(times,times[1:]+[P]))
    g,a,b=diffs[0]
    need(g==158750992638 and 0<a<b<P and b-a==g,diffs[:2])
    need(all(x%486==0 for x,_,_ in diffs),'class')
    bad=[next(i for i in range(64) if pow(2,t,3**(i+1))//3**i==2) for t in (a,b)]
    need(bad==[41,40],bad)
    need([a,b]==[1283427260835715314,1283427419586707952],'witness')
    return dict(depth=L,ternary_modulus=Q,time_period=P,words=len(times),additional_ones=hist,
                listed_even_times_equal=True,lean_blocks=len(checks),minimum_gap=g,
                number_of_minimizing_gaps=sum(d==g for d,_,_ in diffs),
                minimizing_pair=[pairs[a],pairs[b]],first_twos=bad,end_to_beginning=P-times[-1],
                times_sha256=sha256(''.join(f'{e}\n' for e in times).encode()).hexdigest(),
                scope='Finite extendible prefixes. Each word has its own continuation.')


if __name__=='__main__':
    print(json.dumps(compute(),indent=2))
