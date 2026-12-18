#!/usr/bin/env python3
"""Short finite controls by direct modular enumeration and binary masks.

Deliberately includes prefixes that need not extend. No Lean object,
stored search frontier or precomputed transition table is used here.
"""
from fractions import Fraction as Q
from itertools import combinations
from functools import lru_cache
from hashlib import sha256
import json

def need(x,msg):
    if not x:
        raise ValueError(msg)

def val(n):
    need(n,'zero valuation input')
    a=0
    while n%3==0:
        n//=3
        a+=1
    return a

def clean(n):
    while n:
        n,b=divmod(n,3)
        if b==2:
            return False
    return True

def ternary(mask):
    z,u=0,1
    while mask:
        if mask&1:
            z+=u
        mask//=2
        u*=3
    return z

@lru_cache(None)
def independent(n,D):
    return sum(all(w&(w<<d)==0 for d in D) for w in range(1<<n))

def rate(d):
    # Dyadic interval for the positive root.
    a,b=Q(1),Q(2)
    for _ in range(70):
        x=(a+b)/2
        if (x*x-2)*x**(2*d-1)<1:
            a=x
        else:
            b=x
    return a,b

def pressure():
    total=0
    lower=0
    by_d={}
    for d in range(1,7):
        lo,hi=rate(d)
        for D in combinations(range(1,7),d):
            cnt=[]
            for n in range(13):
                c=independent(n,D)
                need(c<=lo**n*2**max(D),('upper',n,D,c))
                if all(k==(2*j+1)*D[0] for j,k in enumerate(D)):
                    need(c*2**max(D)>=hi**n,('lower',n,D,c))
                    lower+=1
                cnt.append(c)
                total+=1
            if D==(1,3):
                by_d['one_three']=cnt
    for d in range(1,6):
        for q in range(1,4):
            D=tuple(q*(2*j+1) for j in range(d))
            for n in range(11):
                # All bits above position n-1 vanish. Test the complete products.
                c=sum(all(clean(x*(1+3**k)) for k in D)
                      for x in map(ternary,range(1<<n)))
                need(c==independent(n,D),('extension',n,D,c))
    return dict(upper=total,lower=lower,product_tests=165,**by_d)

def check_tree(bits,words,n,D):
    nodes=0
    surviving=[x for i,x in enumerate(words) if bits>>i&1]
    if not surviving:
        return 0
    for m in range(n+1):
        groups={}
        for x in surviving:
            groups.setdefault(x%3**m,[]).append(x)
        cap=2**((n-m+D[0])//2) if len(D)==1 else independent(n-m,D)
        for p,G in groups.items():
            need(len(G)<=cap,('subcylinder',p,G,D,cap))
            nodes+=1
            children=[[x for x in G if (x//3**m)%3==a] for a in (0,1)]
            if all(children):
                for k in D:
                    if m+k>=n:
                        continue
                    forks=[]
                    for B in children:
                        forks.append(len({x%3**(m+k) for x in B}) <
                                     len({x%3**(m+k+1) for x in B}))
                    need(sum(forks)<=(0 if len(D)==1 else 1),('block',D,G,m,k))
    return nodes

def affine(n):
    N=3**n
    words=[x for x in range(N) if clean(x)]
    good=set(words)
    slopes=range(4,N,3)
    def survivors(a,b):
        return sum(1<<j for j,x in enumerate(words) if (a*x+b)%N in good)
    masks={a:[survivors(a,b) for b in range(N)] for a in slopes}
    cases=equal=nodes=0
    distinct=set()
    maxima={}
    hist=[0]*(len(words)+1)
    for a,b in combinations(slopes,2):
        D=tuple(sorted(set([val(a-1),val(b-1),val(a-b)])))
        need(len(D) in (1,2),'ultrametric')
        if len(D)==1:
            # A finite depth n leaves the high k bits unchecked. The
            # infinite homogeneous set is {0}, but this finite set is larger.
            tail=sum(1<<j for j,x in enumerate(words) if x%3**(n-D[0])==0)
            need(masks[a][0]&masks[b][0]==tail and tail!=1,('truncation',a,b))
            equal+=1
        for left in masks[a]:
            for right in masks[b]:
                z=left&right
                hist[z.bit_count()]+=1
                distinct.add((D,z))
                cases+=1
    for D,z in sorted(distinct):
        nodes+=check_tree(z,words,n,D)
        key=','.join(map(str,D))
        maxima[key]=max(maxima.get(key,0),z.bit_count())
    need(cases==325*81**2,'normalization range')
    def digest(item):
        return sha256(repr(item).encode('ascii')).hexdigest()
    need(maxima['1,3']==independent(4,(1,3)), 'missed maximizer')
    # The affine family with three coincident valuations need not be zero-only.
    R=sum(3**j for j in range(0,n,2))
    need((survivors(4,0)&survivors(-2,3*R)).bit_count()>=2**((n+1)//2),'affine example')
    return dict(depth=n,normalized_tests=cases,homogeneous_equal_depth=equal,
                distinct_pairs=len(distinct),prefix_tests=nodes,histogram=hist,
                maxima=maxima,sorted_survivor_digest=digest(sorted(distinct)))

def powers():
    for n in range(9):
        N=3**n
        seen={pow(4,a,3*N) for a in range(N)}
        need(seen==set(range(1,3*N,3)),('period',n))
        need(pow(4,N,3*N)==1,'collision control')
    hits=[a for a in range(4096) if clean(1<<a)]
    need(hits==[0,2,8],'digit control')
    need(all(not clean((1<<m)*2) for m in range(0,1024,2)),'odd exponent')
    return dict(full_periods=9,hits_below_4096=hits,
                period_counts=[3**n for n in range(9)])

if __name__=='__main__':
    print(json.dumps(dict(pressure=pressure(),affine=affine(4),powers=powers()),indent=2))
