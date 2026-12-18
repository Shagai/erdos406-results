#!/usr/bin/env python3
"""Independent multiplication-carry check for shifts 2 and 8.

Follow both multiplications from their carry zero. Delete states that do
not support arbitrarily long paths. Compare every labelled transition
of the remaining graph with the required spacing between successive 1s.
"""
from fractions import Fraction as Q
import json


def need(ok, detail):
    if not ok:
        raise ArithmeticError(detail)


def graph():
    start = (0, 0)
    states = [start]
    edges = {}
    for p in states:
        edges[p] = {}
        for bit in (0, 1):
            values = [c + m*bit for c, m in zip(p, (4, 256))]
            if any(v % 3 == 2 for v in values):
                continue
            q = tuple(v//3 for v in values)
            if q not in states:
                states.append(q)
            edges[p][bit] = q
    live = set(states)
    while True:
        previous = live
        live = {p for p in live if any(q in live for q in edges[p].values())}
        if previous == live:
            break
    need(start in live and len(states) == 10 and len(live) == 6, (states,live))
    good = {p: {a: q for a, q in edges[p].items() if q in live} for p in live}
    # Match the language of extendible prefixes against a countdown,
    # with both languages accepting every finite path.
    todo = [(start, 0)]
    for p, d in todo:
        nexts = {0: d-1} if d else {0: 0, 1: 5}
        need(good[p].keys() == nexts.keys(), (p,d))
        for a, j in nexts.items():
            if (good[p][a],j) not in todo:
                todo.append((good[p][a],j))
    need({p for p,d in todo} == live and len(todo) == 6, todo)
    # The finite trap survives six trits, then both extensions fail.
    p = start
    for i in range(6):
        p = edges[p][271//3**i % 3]
    need(not edges[p], p)
    f, counts = [], {p:1 for p in good}
    for n in range(97):
        f.append(counts[start])
        need(f[-1] == (f[n-1]+f[max(0,n-6)] if n else 1), (n,counts))
        need(max(counts.values()) == f[-1], counts)
        counts = {p:sum(counts[q] for q in e.values()) for p,e in good.items()}
    rows = [dict(carries=p,next=[edges[p].get(i) for i in range(2)],live=p in live)
            for p in sorted(states)]
    return start,good,f,rows


def intervals(start,good,f):
    # Multiplication by 2 runs through every unit at the chosen depth.
    # Count extendible prefix classes across a complete period, with
    # positive, negative and 3-divisible starting multipliers.
    n = 10
    period = 2*3**n
    results = []
    for x,r in ((1,0),(-1,0),(17,0),(189,3),(-7*3**8,8)):
        modulus = 3**(n+1+r)
        y = x % modulus
        survivors = []
        for e in range(period):
            if y//3**r % 3 == 1:
                z,p = y,start
                for _ in range(n+1+r):
                    p = good[p].get(z%3)
                    if p is None:
                        break
                    z //= 3
                else:
                    survivors.append(e)
            y = (2*y)%modulus
        need(y == x % modulus and len(survivors)==f[n-5], (x,survivors))
        need(len({i%486 for i in survivors})==1, survivors)
        if x==1:
            need(survivors[0]==0, survivors)
        # Sliding windows on this cyclic list, allowing all starts.
        maxima = []
        for m in range(n+1):
            length = 2*3**m
            doubled = survivors+[period+b for b in survivors]
            best = max(sum(b <= v < b+length for v in doubled) for b in survivors)
            need(best <= f[max(0,m-5)], (x,m,best))
            maxima.append(best)
        results.append(dict(multiplier=x,valuation=r,survivors=survivors,maxima=maxima))
    return dict(depth_above_valuation=n+1,period=period,runs=results)


def decimals():
    scale=10**15
    lo,hi=1285199033245349,1285199033245350
    def sextic(a):
        return a**5*(a-scale)-scale**6
    need(sextic(lo)<0<sextic(hi),'sextic bracket')
    a,b=lo,hi
    for digit in '228391397607':
        den=3**int(digit)*scale**9
        a,b=a**10//den,(b**10+den-1)//den
    need(scale<a<b<3*scale,'logarithm bracket')
    need(Q(lo,scale)**5>2,'first scaling step')
    return dict(scale=scale,bracket=[lo,hi],last=[a,b],log_base_3_digits='228391397607')


if __name__=='__main__':
    start,good,f,rows=graph()
    print(json.dumps(dict(states=rows,F=f,extendible_prefixes=intervals(start,good,f),
                          root=decimals()),indent=2))
