#!/usr/bin/env python3
"""Direct product enumeration. No sparse-word rule, generator, or Lean routines.

The argument treats a word as a residue represented by an ordinary integer.
At step i extend every surviving word by 0, 1 or 2 in position i, then test
the new digit of each product. Later digits cannot affect this test.
"""
from hashlib import sha256
from pathlib import Path
import json,re

A=Path(__file__).resolve().parent
ROOT=A.parent
D=158750992638
T=2*3**41
Q=3**42
B=15911259063453425035


def need(ok,why):
    if not ok:
        raise ValueError(str(why)[:420])


def direct(multipliers,depth):
    levels={1:{a for a in (1,2) if all(a*m%3<2 for m in multipliers)}}
    count=2
    for i in range(1,depth):
        q=3**i
        next_set=set()
        for y in levels[i]:
            for new in (y,y+q,y+2*q):
                count+=1
                if all(m*new//q%3<2 for m in multipliers):
                    next_set.add(new)
        levels[i+1]=next_set
    return levels,count


def trits(k):
    while k:
        k,r=divmod(k,3)
        yield r


def main():
    need(pow(2,T,Q)==1 and pow(2,D,Q)==B and B%3==1,'period')
    mu=(1,4,256)
    singles,tried=direct(mu,42)
    joined,shared=direct(mu+tuple(m*B for m in mu),42)
    need(len(joined[41])==1 and not joined[42],'terminal difference')
    unit=next(iter(joined[41]))
    need(all(2 not in list(trits((unit*m)%(3**41))) for m in (*mu,B,4*B,256*B)),'lift')
    terminal=[[m*(unit+j*3**41)//3**41%3 for m in (*mu,B,4*B,256*B)] for j in range(3)]
    need(all(2 in r for r in terminal),'missing blocked branch')
    # Compare the finished, independently obtained sets to the certificate.
    table=(ROOT/'lean/SpacingTable.lean').read_bytes()
    source=table.decode()
    recorded=json.loads((ROOT/'certificates/lifts.json').read_text())
    written=(ROOT/'paper/paper.tex').read_text().split(r'\secpage{S4}')[1].split(r'\secpage{S5}')[0]
    chunks=re.findall(r'checked [0-9 ]+\[\s*([,0-9\s]+)\]',source)
    times=[2*int(v) for chunk in chunks for v in chunk.split(',')]
    need(len(chunks)==128 and len(times)==6558 and times==sorted(set(times)) and
         times[0]==0 and times[-1]<2*3**38,'table')
    hist=[]
    naive=0
    projected=[]
    for n in range(1,40):
        q=3**n
        # Raw terminal passes need not be extendible. Project from a larger
        # direct search, then witness extendibility by testing the entire
        # finite integer and all products after appending zeros.
        words={w%q for w in singles[n+3]}
        projected.append([n,*[len({w%q for w in singles[n+j]}) for j in range(4)]])
        need(words <= singles[n],('truncation',n))
        p=2*3**(n-1)
        residues=sorted({e%p for e in times})
        mapped={pow(2,e,q) for e in residues}
        need(len(residues)==len(words) and mapped==words,n)
        need(all(all(2 not in trits(m*w) for m in mu) for w in words),('extension',n))
        if n<=12:
            current=1
            passed=[]
            for e in range(p):
                if all(2 not in trits(current*m%q) for m in mu):
                    passed.append(e)
                current=current*2%q
            need({pow(2,e,q) for e in passed}==singles[n] and current==1 and
                 set(residues)<=set(passed),('full period',n))
            naive+=p
        if n>=7:
            g,a=min((b-a,a) for a,b in zip(residues,residues[1:]+[p]))
            hist.append(dict(depth=n,count=len(words),first=a//2,gap=g))
    need(hist==recorded,'all 33 depth records')
    printed=[tuple(map(int,row)) for row in re.findall(
        r'^(\d+) & (\d+) & (\d+)\\\\$',written.replace(',',''),re.M)]
    need(printed==[(r['depth'],r['count'],r['gap']) for r in hist if r['depth'] in (11,26,31,36,39)],
         ('printed table',printed))
    ends=[]
    for a,b in zip(times,times[1:]+[2*3**38]):
        need(b-a>=D and (b-a)%486==0,'gap')
        if b-a==D:
            y=pow(2,a,3**39)
            z=pow(2,b,3**39)
            need(y in joined[39] and y*B%3**39==z and z in singles[39],'minimum')
            counts=[sum(w%3**39==y for w in joined[i]) for i in range(39,43)]
            ends.append(dict(earlier=a,later=b,first_word=y,second_word=z,common_lifts_39_to_42=counts))
    need([e['common_lifts_39_to_42'] for e in ends]==[[1,1,1,0],[1,0,0,0]],ends)
    need(D%486==0 and D+486==158750993124,'grid check')
    print(json.dumps(dict(algorithm='Direct product digits in all three branches at each step',
        spacing_table_sha256=sha256(table).hexdigest(),full_period_exponents=naive,
        full_period_depths=[1,12],direct_words_tested=tried,projected_sets_equal=39,
        projection_columns=['trits','raw','one_extra','two_extra','three_extra'],
        projection_counts=projected,raw_at_39=len(singles[39]),
        direct_extendible_units=len(words),all_depth_rows=hist,printed_table=printed,
        base_gap=D,period=T,power_modulo_3_pow_42=B,shared_lifts_tested=shared,
        shared_counts_by_length=[len(joined[i]) for i in range(1,43)],
        both_minimum_pairs=ends,only_unit_at_depth_41=unit,
        last_columns=['y','4y','256y','z','4z','256z'],last_rows_in_trit_order=terminal,
        lower_bound_with_divisibility=D+486,
        scope='Internal finite cross-check. No assertion of a second start or of optimal separation.'),
        indent=2))


if __name__=='__main__':
    main()
