#!/usr/bin/env python3
"""Rational replay for the strict gap. Enumerate signed balanced digits
directly, and then the larger Boolean envelope checked in Lean. The two
representations deliberately use different state descriptions.
"""
from fractions import Fraction as Q
from itertools import product, combinations
from math import factorial
import json

L = Q(1512876396864, 10**12)
H = Q(1512876396865, 10**12)
W = (3462664, 2288795, 2686745, 1512876, 2436911, 1775919, 1660993, 1000000)
U = (29060933, 20364467, 22590080, 14270412, 21106683, 15830012, 15255630, 10000000)
K, G, b, a = Q(151288, 100000), Q(53, 50), Q(3, 4), Q(4003, 4000)
fee, price, charge = Q(11, 10), Q(1, 256), Q(1, 1350)


def need(h, x):
    if not h:
        raise ArithmeticError(x)


def scalar():
    def poly(x):
        return x*(x-1)*(x*x-1)-1
    need(poly(L)<0<poly(H), 'quartic bracket')
    # The reversal test in the case l != 3k. Compare both possible rows,
    # including the separate ceiling for a forced terminal zero.
    need(H**2 > 2 and H**2/(H**2-1)>Q(7,4), 'c2 lower bound')
    ratios = []
    for num,den in ((H**2,L),(2*H**2,L*Q(7,4))):
        v,z = (num+1)/den/L**2, num/den/2
        need(max(v,z)<Q(19,20),'reversal')
        ratios.append([str(v),str(z)])
    need(Q(1,2*24*20)>charge,'occupancy gain')
    # The ratio case.  The cut is n=125d.
    need(a**125 < fee,'many defects')
    need((a*(1+2*price)/G)**125 < b*b*price,'few defects')
    need(K/a < L*(1-charge),'exponential comparison')
    need((H/(1+charge))**100000 < 3**37618,'rounded exponent')
    need(sum(Q(11,10)**j/factorial(j) for j in range(7))>3,'log 3')
    # Controls for several plausible mistakes.
    need(a**130>fee,'the same comparison at cut 130 must fail')
    need((a*(1+3*price)/G)**125>b*b*price,'third record symbol must fail here')
    need((L*(1-charge))**100000>3**37617,'exponent rounded down too far')
    return dict(lam=[str(L),str(H)], reversal_upper=ratios, gap=str(charge),
                exponent='37618/100000', cut=125,
                few_ratio=str((a*(1+2*price)/G)**125/(b*b*price)),
                many_ratio=str(a**125/fee))


def allowed(j,r):
    p,q,good = r
    return ((good or q or p and not j&2)
            and (not good or ((not j&1 or not q) and (j&2 or p==q))))


def boolean():
    rows = list(product([False, True],repeat=3))
    for j in range(8):
        for r in rows:
            if not allowed(j,r):
                continue
            yield j,(r,)
            if j&1:
                continue
            p,q,g = r
            for s in rows:
                x,y,h = s
                if not allowed(j,s) or not (p or x) or not (q or y):
                    continue
                if q!=y and (j&2 or p==q and x==y) and not (g and h):
                    continue
                yield j,(r,s)


def signed():
    # A single visit uses one pair (P,Q). At a fork both digits change.
    # L denotes the long sign already present in the middle slot.
    for j,last,sgn in product(range(8),(-1,0,1),(-1,1)):
        if bool(j&2)!=bool(last):
            continue
        digits = [(p,q) for p,q in product(range(-1,2),repeat=2)
                  if not last or p in (0,last)]
        for width in range(1,2 if j&1 else 3):
            for row in combinations(digits,width):
                if width==2:
                    (p,q),(r,s) = row
                    if p==r or q==s or (p-r-sgn*(q-s))%3:
                        continue
                flags = tuple((p!=0,q!=0,p-sgn*q in (0,last) and not(j&1 and q))
                              for p,q in row)
                yield j,flags


def run(rows):
    worst = {}
    counts = dict(single=0, fork=0, mixed_record=0, two_marked=0)

    def check(name,x):
        need(x<=1,(name,x))
        worst[name] = max(worst.get(name,0),x)

    for j,branches in rows:
        counts['single' if len(branches)==1 else 'fork'] += 1
        z = [(j>>1)|int(p)|4*int(q) for p,q,_ in branches]
        check('global',sum(W[t]*(1 if r[2] else fee) for t,r in zip(z,branches))/(K*W[j]))
        good = branches[0][2]
        if any(r[2]!=good for r in branches):
            counts['mixed_record'] += 1
            continue
        h = [G*U[t]/(K*U[j]) for t in z]
        if j&1 or not good:
            check('ordinary',sum(h))
        elif len(h)==1:
            check('forced',h[0]/b)
        else:
            if all(r[1] for r in branches):
                counts['two_marked'] += 1
            # For m<=2k all forks are charged. Marked free sites get credit.
            check('early',sum(w*(1 if r[1] else b) for w,r in zip(h,branches)))
            # For m>2k one or both branches must be charged. Use the worse choice.
            check('late',sum(h)-(1-b)*min(h))
    return dict(counts=counts,largest_ratios={k:str(worst[k]) for k in sorted(worst)})


def record():
    for V in (W,U):
        need(0<min(V) and max(V)<=4*min(V),'endpoint')
    direct = list(signed())
    envelope = list(boolean())
    incl = set(envelope)
    need(len(direct)==228 and all(r in incl for r in direct),'missing signed case')
    # A duplicate zero branch cannot be allowed under the global test.
    need(2*W[0]>K*W[0],'branch collision')
    s = run(direct)
    need(s['counts']['two_marked']>0,'two marks at a free fork must be covered')
    return dict(W=W,U=U,K=str(K),G=str(G),gain=str(a),loss=str(b),catalog=str(price),
                numeric=scalar(),signed=s,boolean=run(envelope))


if __name__=='__main__':
    print(json.dumps(record(),indent=2))
