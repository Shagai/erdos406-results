#!/usr/bin/env python3
"""Integer checks for the finite envelope and margins of the large-family proof.
The entropy inequalities themselves are proved in the text, outside Lean.
"""
from fractions import Fraction as Q
from functools import lru_cache
import json
from math import gcd

N = 256
LIMIT = 90

def need(test, reason):
    if not test:
        raise ArithmeticError(reason)

def entropy_bin(a):
    """ceil(N H_2(min(a/N,1/2))) by integer comparison."""
    a = min(a, N//2)
    u = N**N
    v = a**a * (N-a)**(N-a)
    j = ((u-1)//v).bit_length()
    need(v << j >= u and (j == 0 or v << (j-1) < u), (a,j))
    return j

H = [entropy_bin(a) for a in range(N+1)]

def limits(w):
    # Bin (w-1)/N <= x <= w/N for the largest error x. The truncated
    # entropy-to-argument ratio is nonincreasing. The split record also
    # forces x <= H_2(2*x_i) at every level i.
    a=w-1
    upper=min(LIMIT-1,(707*H[2*a]+500*H[a])//(207*a)) if a else LIMIT-1
    lower=next(j for j in range(w) if H[2*j+2]>=a)
    return upper,lower,H[2*w]

def one_bin(w):
    top,low,budget=limits(w)
    @lru_cache(None)
    def prices(p):
        # Keep the cheapest admissible price for each child depth k.
        # A smaller cumulative spend cannot reduce the admissible choices.
        out=[]
        for k in range(top):
            for a in range(low,min(w,budget-p+1)):
                if k == 0 or 2*(p+a)+(k-1)*(N-2*a-2)<=2*budget+H[2*a+2]:
                    out.append(a)
                    break
            else:
                break
        return tuple(out)
    @lru_cache(None)
    def leaves(j,p):
        if not j:
            return 1
        if p+j*low>budget:
            return 0
        v=0
        for k,a in enumerate(prices(p)[:j]):
            y=leaves(j-1,p+a)
            v=max(v,y+min(y,1<<k))
        return v
    caps=[leaves(j,0) for j in range(1,top+1)]
    leaves.cache_clear()
    prices.cache_clear()
    return [w,top,low,budget,caps]

def large_checks():
    def entropy_lt(a,b,c,d):
        m=b*d//gcd(b,d)
        need(b**m < (a**(a*(m//b))*(b-a)**((b-a)*(m//b))) << (c*(m//d)),(a,b,c,d))
    entropy_lt(1,250,377,10000)
    entropy_lt(1,500,209,10000)
    entropy_lt(3,125,164,1000)
    entropy_lt(1,200,46,1000)
    entropy_lt(3,500,53,1000)
    need(4**500 > 3**500*2**207,'kappa')
    need(8**3 > 5**3*2**2,'auxiliary bet')
    need(6**50 > 5**50*2**13 and 3**5 < 2**8,'mixed pair bet')
    x=Q(1,500)
    h=Q(377,10000)
    need(707*h+500*Q(209,10000)<207*LIMIT*x, 'maximum x')
    bar=Q(1,2000)
    need(h/LIMIT<bar,'mean x')
    need((h+1)/45<Q(24,1000),'first f')
    need((h+Q(164,1000))/45<Q(5,1000),'second f')
    need((h+Q(46,1000))/45<x,'third f')
    rho=3*x
    delta=Q(53,1000)+2*rho
    u=bar+Q(3,2)*(Q(12,1000)+2*bar+delta)
    need(Q(1,LIMIT)<Q(12,1000),'inverse number of levels')
    upper=u+delta
    lower=(Q(13,50)*Q(1,2)-bar)/Q(3,5)
    need(upper<lower,'incomparable splits')
    return {k:str(v) for k,v in dict(x=x,mean=bar,rho=rho,delta=delta,auxiliary=u,
                                      mixed_upper=upper,mixed_lower=lower).items()}

def record():
    bins=[one_bin(w) for w in range(1,N//2+1)]
    best=[max(row[-1][i] for row in bins if row[1]>i) for i in range(LIMIT-1)]
    need(max(best)<=180,'leaf bound')
    return {'grid':N,'entropy_ceiling':H[:N//2+1],
            'columns':['upper_bin','max_levels','minimum_price','total_price','bounds_from_one_level'],
            'rows':bins,'by_levels':best,'max_leaves':max(best),'large_d':large_checks()}

if __name__ == '__main__':
    print(json.dumps(record(),indent=2))
