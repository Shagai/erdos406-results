"""Compare direct exponent shifts with Submission II and Ullberg Theorem 6.
Usage: python3 prefix_compare.py SCRATCH REPOSITORY. No repository imports.
"""
from pathlib import Path
import csv, subprocess, sys
from itertools import product
if not __debug__:
    raise SystemExit("Run with assertions enabled.")
base, repo = map(Path,sys.argv[1:])
def table(key):
    with (repo/"certificates"/(key+".tsv")).open() as stream:
        return list(csv.DictReader(stream, delimiter="\t"))
def parse(text):
    return [tuple(map(int,s.split())) for s in text.splitlines()]
def clean(v):
    return all((v//3**d)%3 < 2 for d in range(1, v.bit_length()+1)) and v%3<2

for span in (7,8,9,12,20,36,60):
    for mode in ("count","gap"):
        stop=8
        r=subprocess.run([base/"prefix",str(span),str(stop),mode],capture_output=True,check=True,text=True)
        test=parse(r.stderr)
        for d in range(1,stop+1):
            pop=0
            leaves=set()
            for bits in product((0,1),repeat=d-1):
                x=1+sum(3**j*b for j,b in enumerate(bits,1))
                hits=[i for i in range(1,span+1) if clean((x<<i)%3**d)]
                too_many=len(hits)>=3
                pop+=too_many
                if too_many or (mode=="gap" and len(hits)==2 and
                       ((hits[0]==2)==(hits[1]-hits[0]==2))):
                    leaves.add((d,x,*hits))
            assert test[d-1]==(d,len(leaves),pop)
        assert set(parse(r.stdout))==leaves
print("PASS  14 small runs, complete low words and every individual exponent, including odd spans")
starts=table("starts")
labels={(int(row["interval"]),int(row["depth"])):int(row["viable_starts"]) for row in table("counts")}
def expected(d,w):
    out={}
    for row in starts:
        if row["search"]!="short" or int(row["depth"])!=d: continue
        times=tuple(2*t for t in map(int,row["offsets_in_powers_of_four"].split(",")) if 0<2*t<w)
        if len(times)>=3:
            x=int(row["first_unit"])
            assert x not in out
            out[x]=times
    assert len(out)==labels[w,d]
    return out

small=parse((base/"small").read_text())
sc=parse((base/"smallcounts").read_text())
mc=parse((base/"mediumcounts").read_text())
medium=parse((base/"medium").read_text())
for data,counters,w in [(small,sc,50002),(medium,mc,250002)]:
    assert len(counters)==63
    for d in range(57,64):
        hit={x:tuple(times) for k,x,*times in data if k==d and len(times)>=3}
        assert len(hit)==counters[d-1][2] and hit==expected(d,w)
        print(f"width {d:2d}, W={w:6d}: {len(hit):3d} count failures. All starts and offsets agree.")
    assert all(len(times)==3 for k,x,*times in data if k>=57 and len(times)>=3)
print("PASS  Two direct bounded searches without grouped labels")
# Independently handle the final widths using full, untruncated binary shifts.
def lift(x,s,d):
    power=3**d
    for y in (x, x+power):
        if all(((y<<a)//power)%3!=2 for a in s):
            yield y
m=expected(63,250002)
for d in range(64,86):
    m={y:t for x,t in m.items() for y in lift(x,t,d-1)}
    assert m==expected(d,250002)
    if d>=84: print(f"width {d}, W=250002: {m}")
print("PASS  All 22 later widths for the 250,002 window")
# At 63 the entire joint failure set consists of malformed triples.
# Use reduced multipliers here to avoid tens of thousands of bits for every shift.
frontier=[(x,a,b) for d,x,a,b in (row for row in small if row[0]==63)]
assert len(frontier)==len(set(frontier))==sc[-1][1]
assert all((a==2)==(b-a==2) and 0<a<b<=50000 for x,a,b in frontier)
p={a:pow(2,a,3**165) for a in range(2,50001,2)}
print("Ullberg comparison, combined failures at widths 62, 63:",sc[-2][1],sc[-1][1])
total=sum(n for _,n,_ in sc)
for d in range(64,166):
    power=3**(d-1)
    child=[]
    for x,a,b in frontier:
        u=(p[a]*x//power)%3
        v=(p[b]*x//power)%3
        # Raising x by power adds 1 to both digits (a and b even).
        if u!=2 and v!=2: child.append((x,a,b))
        if u!=1 and v!=1: child.append((x+power,a,b))
    frontier=child
    total+=len(frontier)
    if d==164: final=set(frontier)
print("Combined total nodes",total,"at 164",len(final),"at 165",len(frontier))
N=685598783001904999431135195596365659361109127319221825344951120177258184171560
assert total==145775628 and not frontier and (pow(2,N,3**164),15222,28576) in final
def first_bad(n):
    v=pow(2,n,3**167)
    return next(i for i in range(167) if (v//3**i)%3==2)
bad=[first_bad(N+j) for j in (0,15222,28576)]
assert bad==[166,164,166]
print("PASS  Theorem 6, combined width 165, first forbidden positions",bad)
print("PASS  The count-only minimum is 63. The gap condition still fails at 164.")
