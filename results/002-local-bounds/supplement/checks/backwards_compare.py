"""Check backward traversal, then the last six steps of the long theorem.
Run from audit with Python 3.10+, arguments BINARY RELEASE [controls|full].
"""
import csv
import subprocess
import sys
from pathlib import Path
from collections import Counter
from itertools import product
if not __debug__:
    raise SystemExit("Use Python with assertions enabled.")
exe,repo=map(Path, sys.argv[1:3])
mode=sys.argv[3]
assert mode in ("controls","full")

def check_clean(x):
    while x and x%3<2:
        x//=3
    return not x

def read(text,k,d,h,c):
    group=-1
    leaves={}
    lines=text.strip().splitlines()
    assert lines[-1]=="end"
    for row in lines[:-1]:
        tag,*values=row.split()
        if tag=="group":
            group+=1
            assert values==[str(group)]
        else:
            assert tag=="hit"
            x,*p=map(int,values)
            assert 0<x<3**h and x%(3**d)==1+3**k*group and x not in leaves
            assert len(p)>=c and sorted(set(p))==p and 0<=p[0]<p[-1]<2*3**(k-1)
            leaves[x]=p
    assert group+1==3**(d-k)
    return leaves

def normalize(leaves,k,h,c):
    P=3**(k-1)
    M=3**h
    # Now apply the span in time, without using ranks. In reverse time
    # the largest p is the first forward hit.
    runs=Counter()
    for y,positions in leaves.items():
        assert all(check_clean(y*pow(4,-p,M)%M) for p in positions)
        valid=False
        for i,p in enumerate(positions[c-1:],c-1):
            times=tuple(p-t for t in reversed(positions[:i+1]) if p-t<=P)
            if len(times)>=c:
                valid=True
                x=y*pow(4,-p,M)%M
                runs[x,times]+=1
        assert valid
    return runs

def controls():
    cases=0
    wrapped=exact=nohits=0
    for k,d,h in ((1,1,3),(2,3,5),(3,3,5),(3,4,7),(4,5,7),(5,6,9)):
        P=3**(k-1)
        M=3**h
        for c in (2,3,4,5,6):
            rows=subprocess.check_output([exe,*map(str,(k,d,h,c,2))],text=True,stderr=subprocess.DEVNULL)
            leaves=read(rows,k,d,h,c)
            ref={}
            for y in range(1,M,3**k):
                positions=[i for i in range(2*P) if check_clean(y*pow(4,-i,M)%M)]
                if any(positions[j+c-1]-positions[j]<=P for j in range(len(positions)-c+1)):
                    ref[y]=positions
            assert leaves==ref
            runs=normalize(leaves,k,h,c)
            units={}
            for low in product([0,1],repeat=h-1):
                x=1+sum(d*3**i for i,d in enumerate(low,1))
                times=tuple(t for t in range(P+1) if check_clean((x<<(2*t))%M))
                if len(times)>=c:
                    units[x]=times
                    exact+=times[-1]==P
            # A duplicate at the left edge of the second period can be
            # truncated. The maximal list per normalized start must be whole.
            longest={}
            for x,times in runs:
                assert units[x][:len(times)]==times
                if len(times)>len(longest.get(x,())): longest[x]=times
            assert units==longest
            wrapped+=sum(any(p[i]<P<=p[i+c-1] and p[i+c-1]-p[i]<=P
                            for i in range(len(p)-c+1)) for p in leaves.values())
            cases+=1
            nohits+=not bool(units)
    assert min(wrapped,exact,nohits)>0
    print(f"PASS  {cases} small cases against all labels, all inverse offsets and all forward words")
    print(f"Included {wrapped} wrapping lists, {exact} forward endpoint hits, {nohits} empty cases")

def table(name):
    with (repo/"certificates"/(name+".tsv")).open() as f:
        return list(csv.DictReader(f,delimiter="\t"))

def full():
    k,d,h,c=15,21,57,5
    P=3**(k-1)
    M=3**h
    leaves=read((Path(__file__).resolve().parents[1]/"logs"/"backwards.tsv").read_text(),k,d,h,c)
    # Check the complete hits per surviving factor, separate from Rust.
    # Invert every exponent over one low period then copy the overlap.
    low=3**k
    table4=[]
    for i in range(P):
        v=pow(4,-i,low)
        if check_clean(v): table4.append(i)
    assert len(table4)==2**(k-1)
    coeffs=[(p,pow(4,-p,M)) for i in (0,P) for n in table4 for p in [i+n]]
    for y,positions in leaves.items():
        assert [p for p,f in coeffs if check_clean((y*f%M)//low)]==positions
    print("PASS  Direct inverse powers for all",len(leaves),"surviving labels,",
          len(leaves)*len(coeffs),"positions after the low test")
    runs=normalize(leaves,k,h,c)
    assert max(len(t) for x,t in runs)==5
    starts={x:t for x,t in runs}
    assert len(starts)==len(runs)
    print("PASS  No six-hit group. Multiplicities of five-hit groups",sorted(Counter(runs.values()).items()))
    print("Duplicate occurrences before normalization",sum(runs.values())-len(starts))
    counts={int(t["depth"]):int(t["viable_starts"]) for t in table("counts")
            if int(t["interval"])==2*P+2}
    rows=table("starts")
    for width in range(57,64):
        listed={int(t["first_unit"]):tuple(map(int,t["offsets_in_powers_of_four"].split(",")))
                for t in rows if t["search"]=="long" and int(t["depth"])==width}
        assert len(starts)==counts[width] and starts==listed
        print(f"PASS  Width {width}, {len(starts)} distinct starts with matching offsets")
        if width<63:
            # Try all three lifts explicitly. No pruning by the first digit.
            starts={z:steps for x,steps in starts.items() for z in (x,x+M,x+2*M)
                    if all(check_clean(z*pow(2,2*a,3*M)%(3*M)) for a in steps)}
            M*=3
    assert not starts

if mode=="controls": controls()
else: full()
