"""Check examples and all boundary rows in ordinary exponents, plus arithmetic stress tests.
Run from audit directory with the repository path. Standard Python 3.10+.
"""
import csv,sys,random
from pathlib import Path
if not __debug__: raise SystemExit("Use Python assertions")
root=Path(sys.argv[1])/"certificates"
def data(name):
    with (root/(name+".tsv")).open() as f:
        return list(csv.DictReader(f,delimiter="\t"))
def digs(n,d):
    v=pow(2,n,3**(d+1))
    return "".join(str(v//3**j%3) for j in range(d+1))
def numbers(s):
    return tuple(map(int,s.split(',')))
def csvlist(a):
    return ",".join(map(str,a))

verified=[]
for row in data("witnesses"):
    w,d,n=[int(row[k]) for k in ("interval","digits","first_exponent")]
    times=numbers(row["exponent_offsets"])
    assert n>=0 and n%2==0 and times[0]==0 and all(i%2==0 for i in times)
    assert list(times)==sorted(set(times)) and times[-1]<w-1
    words=[digs(n+i,d) for i in times]
    assert all("2" not in a[:-1] for a in words)
    extra="".join(a[-1] for a in words)
    assert extra==row["next_digits"]
    verified.append((w,d,len(times)))
    if len(times)==3:
        assert n==0 and times==(0,2,8)
        assert all("2" not in digs(t,9) and 2**t<3**10 for t in times)
    print("PASS  Ordinary exponents",w,d,len(times),"next digits",extra)
assert sorted(verified)==[(50002,62,4),(250002,84,4),(250002,85,3),(9565940,62,5),(9565940,101,4)]
lines=["window\twidth\tfirst_exponent\toffsets_in_n\tperiod_in_n\tnext_0\tnext_1\tnext_2"]
for row in data("boundary"):
    d,w,x=[int(row[k]) for k in ("depth","interval","first_unit")]
    m=3**d
    offsets=[2*t for t in numbers(row["half_offsets"])]
    assert 0<x<m and x%3==1 and offsets[0]==0 and offsets[-1]<w-1
    assert sorted(set(offsets))==offsets and len(offsets)==(5 if w==9565940 else 4)
    # 4**(3**(j-1)) = 1 + 3**j modulo 3**(j+1). Choose the correcting digit.
    n=0
    for j in range(1,d):
        q=3**j
        diff=x-pow(2,n,3*q)
        assert diff%q==0
        n+=2*(q//3)*(diff//q%3)
    period=2*(m//3)
    assert 0<=n<period and pow(2,n,m)==x
    nexts=[]
    for i in range(3):
        words=[digs(n+i*period+t,d) for t in offsets]
        assert all("2" not in u[:d] for u in words)
        nexts.append("".join(u[d] for u in words))
    assert len(set(nexts))==3 and all("2" in a for a in nexts)
    assert nexts[int(nexts[0][0])*(-1)%3]==row["carry_digits"]
    lines.append("\t".join(map(str,(w,d,n,csvlist(offsets),period,*nexts))))
assert len(lines)==10
print("PASS  All nine terminal rows realized by ordinary exponents. All 27 lifts tested.")
Path("logs/boundary-powers.tsv").write_text("\n".join(lines)+"\n")

rng=random.Random(406)
M=3**19
tested=0
fail=[0]*4
for k,b in [(12,125000),(15,4782969)]:
    P=3**(k-1)
    R=M//(3*P)
    N=M**3
    G=pow(4,P*R,N)
    mu,lam=divmod(G//M,M)
    assert G%M==1 and lam%3==1
    roots=[]
    for j in range(R):
        z=(pow(4,j*P,M)-1)//3**k
        roots.append(z)
        triplets=[(0,0,0),(P-1,M-1,M-1),(P,M-1,0),(P+b-1,0,M-1),
                  (P+b-1,1,1),(P//2,2,2)]
        triplets.extend((rng.randrange(P+b),rng.randrange(M),rng.randrange(M)) for i in range(4))
        for p,r,s in triplets:
            e=j+R*(r+M*s)
            full=pow(2,2*(p+e*P),N)
            V=pow(4,j*P+p,N)
            a=V%M
            c,bmid=divmod(V//M,M)
            quot,w=divmod(a*lam,M)
            carry,mid=divmod(bmid+r*w,M)
            quad=r*(r-1)//2*w*lam
            top=c+carry+r*(quot+bmid*lam+a*mu)+quad+s*w
            assert (a+M*mid+M*M*top)%N==full
            for i,term in enumerate([carry,r*quot,quad,s*w]):
                fail[i]+=bool(term%M)
            # Check the exact reduced expression in frontier.cpp, too.
            Z=(pow(4,e*P,N)-1)//3**k
            u,z0=divmod(Z,R)
            assert z0==z
            A=pow(4,p,N)
            high=N//3**k
            Q=(A//3**k+z*(A%high))%high//R
            assert (Q+(A%(M*M))*u)%(M*M)==full//M
            tested+=1
    assert sorted(roots)==list(range(R))
    print("PASS  Permutation of all",R,"roots at depth 19, K =",k)
assert all(i>0 for i in fail)
print("PASS ",tested,"exact product comparisons, fixed seed 406")
print("Changed top words on dropping the carry, linear quotient, quadratic or s term:",*fail)
print("The product comparisons stress the formulas. Some samples have inadmissible low digits.")
