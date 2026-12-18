#!/usr/bin/env python3
"""Finite cyclic controls for the product and separated-shift bounds.

At each tested depth, enumerate binary trits by indexing multiplication
by 2 modulo 3^(m+1). Test all nonempty sets of surviving residues against
the full set of translations under which they survive together.
"""
from fractions import Fraction as F
from itertools import combinations
import json


def need(condition, detail):
    if not condition:
        raise ArithmeticError(detail)


def period(m, x=1):
    need(x != 0, 'zero orbit')
    while x % 3 == 0:
        x //= 3
    power = 3**(m+1)
    start = x % power
    y = start
    hits = []
    for e in range(2*3**m):
        need(y != start or not e, (m,x,e))
        t = y
        while t and t%3 < 2:
            t //= 3
        if not t:
            hits.append(e)
        y = 2*y % power
    need(y == start and len(hits)==2**m, (m, x))
    return tuple(hits)


def sweep(m):
    hits = period(m)
    p = 2*3**m
    translations = {a: frozenset((b-a)%p for b in hits) for a in hits}
    rows = []
    for k in range(1,len(hits)+1):
        total, best, sharp = 0, 0, 0
        for U in combinations(hits, k):
            T = frozenset.intersection(*(translations[u] for u in U))
            sums = {(t+u)%p for t in T for u in U}
            need(len(sums)==k*len(T) and sums.issubset(hits),(U,T))
            need(k*len(T)<=2**m,(m,U,T))
            if k*2 > 2**m:
                need(len(T)==1,(m,U,T))
            best = max(best,len(T))
            total += 1
            sharp += k*len(T) == 2**m
        rows.append([k,total,best,sharp])
    need(sum(r[1] for r in rows)==2**len(hits)-1,m)
    return dict(m=m, period=p, hits=hits, sizes_totals_maxima_equalities=rows)


def variants():
    rows=[]
    for m in range(7):
        p=2*3**m
        target=period(m)
        for x in (1,2,-1,5,27,-21,39,123456):
            got=period(m,x)
            shifts=[(v-got[0])%p for v in target]
            align=[s for s in shifts if sorted((s+g)%p for g in got)==list(target)]
            need(len(align)==1,(x,m))
            rows.append([m,x,align[0]])
    return rows


def large_shifts():
    # Vary the high part of each shift separately, including shifts
    # far beyond the interval. Keep the low m=3 residues distinct.
    data=[]
    for n in range(6):
        p=2*3**(n+3)
        legal=set(period(n+3))
        q=0
        nonempty=0
        best=0
        for A in combinations(period(3)[1:],5):
            for lift in (0,1,10**24+19):
                S=[0]+[a+54*lift*(i+1)**2 for i,a in enumerate(A)]
                T={t for t in legal if all((t+s)%p in legal for s in S)}
                need(len({t%54 for t in T})<=1, (n,S,T))
                need(len(T)<=8*F(142842271,10**8)**n, (n,S,T))
                q+=1
                nonempty+=bool(T)
                best=max(best,len(T))
        data.append(dict(period=p, n=n, tests=q, nonempty=nonempty, maximum=best))
    return data


if __name__=='__main__':
    small=[sweep(m) for m in range(5)]
    total=sum(row[1] for case in small for row in case['sizes_totals_maxima_equalities'])
    need(total==65809,total)
    upper=F(142842271,10**8)
    need((upper**2-2)*upper**9>1 and upper**2>2,upper)
    need(2*3**30==411782264189298 and 121400 < 8*upper**27 < 121401,'rounding')
    print(json.dumps(dict(rectangles=total,periods=small,translated_orbits=variants(),
          longer_patterns=large_shifts(),example=dict(length=2*3**30,modulus=54,
          shift_residues_required=6, class_cap=1, starts_cap=121400,
          comparison_root=str(upper))),indent=2,sort_keys=True))
