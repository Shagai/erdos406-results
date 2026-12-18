#!/usr/bin/env python3
"""Bottom-up comparison using every admissible price and no recursion.
No imports from threshold.py. The entropy ceilings use rational powers.
"""
from fractions import Fraction
import json

D=256
def units(k):
    p=Fraction(min(k,D//2),D)
    q=1-p
    r=p**int(D*p)*q**int(D*q)
    for m in range(D+1):
        if r * 2**m >= 1:
            return m
    raise ValueError(k)
e=[units(k) for k in range(D+1)]

def direct(w):
    t=w-1
    top=max(j for j in range(1,90) if
            j*t <= e[2*t]+Fraction(500,207)*(e[2*t]+e[t]))
    admissible=[j for j in range(w) if t<=e[2*j+2]]
    h=e[2*w]
    options=[]
    for p in range(h+1):
        row=[]
        for a in admissible:
            if p+a>h:
                continue
            # Algebraically solve the inequality for the largest k.
            # The slope is nonnegative and may vanish in the last bin.
            denom=D-2*a-2
            k=top if not denom else 1+(2*(h-p-a)+e[2*a+2])//denom
            row.append((p+a,1<<min(k,top)))
        options.append(row)
    old=[1]*(h+1)
    results=[]
    for j in range(top):
        new=[]
        for row in options:
            new.append(max((old[z]+min(old[z],cost,1<<j) for z,cost in row), default=0))
        old=new
        results.append(old[0])
    return [w,top,min(admissible),h,results]

if __name__=='__main__':
    print(json.dumps([direct(w) for w in range(1,129)],separators=(',',':')))
