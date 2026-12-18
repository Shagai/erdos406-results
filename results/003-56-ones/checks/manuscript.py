"""Check the two tables and examples in the TeX source using Python integers."""
from pathlib import Path
from collections import Counter
from math import gcd
import gzip, re

if not __debug__:
    raise ValueError("use Python with assertions")
root=Path(__file__).resolve().parent.parent
tex=(root/'paper/56-ones.tex').read_text().replace(r'\,','').replace(r'\mathbf{0}','0')
trace=gzip.decompress((root/'certificates/traversal.txt.gz').read_bytes())
tail=(root/'checks/rot54.txt').read_bytes()
assert trace.endswith(tail)
rows=trace[:-len(tail)].decode().splitlines()
counts=Counter(row.split()[0] for row in rows)
def trits(x):
    while x:
        x,t=divmod(x,3)
        yield t
def score(r,d,j):
    return sum(t*3**((i+j)%d) for i,t in enumerate(trits(r)))
def joint(d,*rs):
    return sum(max(score(r,d,j) for r in rs) for j in range(d))
def columns(begin,end):
    block=tex.split(begin,1)[1].split(end,1)[0]
    return [line.split('&') for line in block.splitlines() if line.count('&')==3]
def num(field):
    return int(re.findall(r'\d+',field)[-1])
periods=columns(r'\sub{Sufficient periods}',r'\sub{The test at each lift}')
table=columns(r'\head{4}',r'\sub{Checking a terminal class}')
steps=[num(line[2]) for line in periods[1:]]
assert len(steps)==6
h,a,b,c,d,f=steps
assert h==2*3**12
factors=[num(line[3]) for line in periods[2:]]
assert [x*y for x,y in zip(steps,factors)]==steps[1:]
assert factors==[66430,22607,1558,729,757]
for step,mod in zip(steps,[3**13,3**72-1,3**78-1,3**54-1,3**19,3**108-1]):
    assert f%step==0 and pow(2,8+step,mod)==256
assert pow(2,c,3**19)==1+668*3**13 and gcd(668,729)==1
assert 2*f < 2**86
print('PASS six periods, factors, 19-trit extension and bit bound')
numbers=[[num(t) for t in line[1:]] for line in table[1:]]
assert len(numbers)==6
kept=[counts[k] for k in 'PACDE']+[0]
assert numbers==list(map(list,zip([h]+[u*v for u,v in zip(factors,kept)],
    [counts['P'],counts['A'],counts['B'],3711502,2053767,0],kept)))
summary=tail.decode().splitlines()
for j,triple in enumerate(numbers):
    line=summary[1+j].split()
    if j==0:
        assert triple==[h,int(line[1]),int(line[1])]
    else:
        visited=int(line[line.index('tested')+1])
        accepted=int(line[line.index('retained')+1])
        single=int(line[line.index('single')+1]) if 'single' in line else accepted
        assert triple==[visited,single,accepted]
assert summary[5].split()[4]=='12034752'
assert 64*counts['D']==12034752 and '12034752' in tex
assert sum(t[0] for t in numbers)==2975267648
print('PASS all six rows and',len(rows),'tree events')
assert ''.join(map(str,reversed(list(trits(3660)))))=='12000120'
assert [(3660-1)%(3**k-1)+1 for k in [4,6]]==[60,20]
assert [[score(r,2,j) for j in [0,1]] for r in [60,20]]==[[12,4],[4,12]]
assert joint(2,60,20)==4*sum(trits(3660))==24
print('PASS two-phase example')
exponent=int(tail.decode().splitlines()[-2].split()[-1])
assert 0<=exponent<f and str(exponent) in tex
for width in (13,19):
    assert pow(2,exponent+f,3**width)==1
def representative(k):
    mod=3**k-1
    return (pow(2,exponent+f,mod)-2)%mod+1
x,y,z,t=map(representative,[72,78,54,108])
assert [sum(trits(r)) for r in (x,y,z,t)]==[49,49,41,61]
assert joint(6,x,y,z)==53*364 and joint(18,x,z)==53*193710244
assert 'E '+str(exponent%d) in rows
print('PASS terminal example',exponent,'two joint totals 54, final cost 62')
