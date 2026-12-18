#!/usr/bin/env python3
"""Exact finite checks for repeated levels and the sharp examples.

The local checks enumerate the two orientations separately. The word
tests use ordinary bit masks. The affine counterexample is integral,
so there is no ambiguity about infinite extensions of its prefixes.
"""
import json
from fractions import Fraction as F
from itertools import product

L = F(357, 250)


def need(ok, problem):
    if not ok:
        raise ArithmeticError(problem)


def endpoint():
    def previous(c, x, y):
        return ((1000 if c else 702) * (1000 if x else 800) * (1000 if y else 838)
                * (1000 if c+x else 877) * (1000 if c+y else 955))

    def after(p, q, z):
        return ((1000 if p else 702) * (1000 if q else 800) * (1000 if z else 838)
                * (1000 if q+z else 877) * (1000 if p+z else 955))

    out = []
    for orientation in ('one child', 'r smaller', 'r larger'):
        ratios = []
        unary = orientation == 'one child'
        for c, x, y in product((0, 1), repeat=3):
            if not unary and not c:
                continue
            child = list(product(range(x+1), range(y+1), range(2)))
            for positions in product(child, repeat=1 if unary else 2):
                if not unary:
                    (p, q, z), (u, v, w) = positions
                    if z+w > 1:
                        continue
                    if orientation == 'r smaller' and (p*u or z*v or w*q):
                        continue
                    if orientation == 'r larger' and (q*v or z*u or w*p):
                        continue
                val = F(sum(after(*t) for t in positions), previous(c, x, y))
                ratios.append((val, [c, x, y], positions))
        high, prev, children = max(ratios)
        need(high < L, (orientation, high, prev, children))
        out.append(dict(orientation=orientation, permitted=len(ratios), maximum=str(high),
                        previous=prev, children=children))
    return out


def table():
    costs, result = {}, []
    for middle in (False, True):
        p0, q0 = (F(11, 10), F(11, 10)) if middle else (F(27, 25), F(28, 25))
        rows = []
        for a,b,c,p,q in product((0,1), repeat=5):
            row = []
            for y in (0,1):
                if a*b or (not middle and p*q) or y*(a+b+c):
                    value = F(0)
                else:
                    value = (L**(a+b+c-3*y+y*(p+q)-c*(a+b)) *
                             p0**(y-p) * q0**(y-q) * q0**(a*q-y*p))
                    if middle:
                        value *= p0**(a*p-y*q)
                costs[middle,a,b,c,p,q,y] = value
                row.append(value)
            total = sum(row)
            need(0 <= total <= L, (middle, a,b,c,p,q,total))
            rows.append(total)
        result.append(dict(middle=middle, rows=len(rows),
                           positive_sums=[str(x) for x in sorted(set(rows)) if x],
                           maximum=str(max(rows))))
    return costs, result


def padded(costs):
    n = 10
    checks = valid = collisions = 0
    examples = []
    for r in range(1, 7):
        for k in range(1, 15):
            if k in (r, 2*r):
                continue
            inner = r < k < 2*r
            if inner or k < r:
                u, v = abs(r-k), 2*r-k
            else:
                u, v = k-2*r, k-r
            M = max(2*r, k)
            lags = (r,2*r,k,u,v,0)
            need(min(u,v)>0 and max(lags)==M, lags)
            checks += 1
            if len(set(lags)) < len(lags):
                collisions += 1
            count = 0
            for w in range(1<<n):
                if w & ((w<<r) | (w<<(2*r)) | (w<<k)):
                    continue
                value = F(1)
                for i in range(n+M):
                    key = (inner,) + tuple(((w<<d)>>i)&1 for d in lags)
                    value *= costs[key]
                need(value == 1, (lags,w,value))
                count += 1
            valid += count
            need(count <= L**(n+M), (r,k,count))
            if (r,k) in ((1,3),(2,1),(2,3),(3,4),(4,6),(6,9),(6,14)):
                examples.append([r,k,u,v,count])
    need(checks == 72 and collisions > 0, checks)
    return dict(length=n, parameters=checks, coinciding_lags=collisions,
                admissible_words=valid, examples=examples)


def clean(x):
    if x < 0:
        return False
    while x:
        x, d = divmod(x, 3)
        if d==2:
            return False
    return True


def valuation(n):
    need(n != 0, 'coincident points')
    t = 0
    while n % 3 == 0:
        t += 1
        n //= 3
    return t


def caution():
    rows = [(1,0),(28,0),(-2,111),(25,84)]
    xs = [0,36,1,10]
    outputs = [[a*x+b for a,b in rows] for x in xs]
    need(all(clean(v) for row in outputs for v in row), outputs)
    gaps = [valuation(a-b) for i,(a,_) in enumerate(rows) for b,_ in rows[i+1:]]
    need(gaps == [3,1,1,1,1,3] and all(a%3 == 1 for a,_ in rows), gaps)
    depths = [valuation(a-b) for i,a in enumerate(xs) for b in xs[i+1:]]
    need(depths == [2,0,0,0,0,2], depths)
    return dict(rows=rows, inputs=xs, outputs=outputs, slope_gaps=gaps, fork_depths=depths)


def examples():
    out = []
    n = 16
    for slopes, forbidden in [([1,4,10,13],[1,2])] + [
        ([1]+[1+3**i for i in range(1,2*d,2)], list(range(1,2*d,2))) for d in (3,4,5)
    ]:
        cnt = [0]*(n+1)
        for w in range(1<<n):
            x = sum(3**i for i in range(n) if w>>i & 1)
            ok = not any(w & (w<<k) for k in forbidden)
            need(ok == all(clean(a*x) for a in slopes), (w,slopes))
            if ok:
                cnt[w.bit_length()] += 1
        for i in range(n):
            cnt[i+1] += cnt[i]
        out.append(dict(slopes=slopes, forbidden=forbidden, counts=cnt))
    return out


def rates():
    out = []
    scale = 10**15
    for d, lo, digits in [(3,1465571231876768,347934471316),
                          (4,1441315482190680,332743616327),
                          (5,1428422708916076,324564760870)]:
        def eq(t):
            return (t*t-2)*t**(2*d-1)-1
        lower, upper = F(lo, scale), F(lo+1, scale)
        need(lower*lower > 2 and eq(lower)<0<eq(upper) and lower>L, d)
        if d == 3:
            need(lower**3-lower**2<1<upper**3-upper**2, d)
        a, b = lo, lo+1
        for digit in str(digits):
            unit = scale**9*3**int(digit)
            a, b = (a**10-1)//unit, b**10//unit+1
        need(scale<a<b<3*scale, (a,b))
        out.append(dict(d=d, root_numerators=[lo, lo+1], root_denominator=scale,
                        log3_numerators=[digits,digits+1], log3_denominator=10**12,
                        residual_numerators=[a,b]))
    return out


if __name__ == '__main__':
    costs, branches = table()
    print(json.dumps(dict(rate=str(L), endpoints=endpoint(), branches=branches,
                          padded=padded(costs), caution=caution(), examples=examples(),
                          rates=rates()),sort_keys=True,indent=2))
