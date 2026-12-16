"""Check the compiled traversals against direct enumeration and stress boundary cases."""
import subprocess
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from src.certificate import (advance, base_positions, check, clean, crop,
                             exponent_to_unit, normalize, rows)


def brute(k, bound, target, d, h):
    # Enumerate the entire exponent period, with no search tree or digit lifting.
    period, R = 3**(k-1), 3**(d-k)
    roots = {r:[] for r in range(R)}
    for level in range(d,h+1):
        n = 3**(level-1)
        flags = []
        a = 1
        for i in range(n+bound):
            flags.append(int(clean(a)))
            a = a*4 % (3**level)
        active, starts = set(), {}
        count = sum(flags[:bound])
        for i in range(n):
            count += flags[i+bound]
            if count>=target and flags[i]:
                j = i//period
                active.add((pow(4, j*period, 3**level)-1)//3**k)
                starts[pow(4,i,3**level)] = tuple(x for x in range(bound+1) if flags[i+x])
            count -= flags[i]
        histogram = [0]*R
        for z in active:
            histogram[z%R]+=1
        for z, c in enumerate(histogram):
            roots[z].append(c)
    return {r:tuple(t) for r,t in roots.items()},active,starts


def run(units, exponents):
    cases = [(1,1,2,1), (1,1,2,2), (2,3,2,2), (2,3,3,2), (2,2,2,3),
             (2,3,4,3), (3,9,4,3), (3,7,3,3), (3,9,5,3), (3,8,3,4)]
    for k,b,c,d in cases:
        h=3*d
        anchors=base_positions(k,b,h)
        ref, labels, starts=brute(k,b,c,d,h)
        for kind, exe, extra in [("units",units,[h]),("exponents",exponents,[])]:
            data = subprocess.check_output([str(exe),*map(str,[k,b,c,d,*extra,2])],
                                           text=True,stderr=subprocess.DEVNULL)
            actual, frontier=rows(data,kind,k,b,c,d,h,len(anchors))
            if kind=="exponents":
                actual={exponent_to_unit(i,k,d):t for i,t in actual.items()}
                frontier={exponent_to_unit(i,k,h) for i in frontier}
            check(actual==ref and frontier==labels, f"failed exhaustive {k,b,c,d,kind}")
        check(normalize(labels,anchors,k,b,c,h)==starts, "wrong normalized lists")
        check(advance(starts,h,c)==brute(k,b,c,d,h+1)[2], "wrong lift of starting units")
        if b>1:
            check(crop(starts,b-1,c)==brute(k,b-1,c,d,h)[2],"strict boundary")
    for exe, args in [(units,[15,4782970,5,19,57,1]),(units,[3,9,3,4,57,2]),
                       (exponents,[2,3,3,20,1]), (exponents,[3,9,3,4,0])]:
        p=subprocess.run([str(exe),*map(str,args)],stdout=subprocess.PIPE,stderr=subprocess.PIPE)
        check(p.returncode==2, "out-of-range parameters accepted")
    print(f"PASS  {len(cases)} exhaustive model cases, cross-checks and parameter guards")


def mutations():
    """The minimal case has one live depth-one root with only the two endpoints."""
    args=("units",1,1,2,1,1,2)
    sample="parameters 1 1 2 1 1 2\nroot 0 1\nleaf 0 0\nend\n"
    rows(sample,*args)
    for bad in (sample.replace(" 0 1\n"," 0 2\n"),sample.replace("leaf 0 0","leaf 0 1"),
                sample.replace("leaf 0 0\n",""),sample+"end\n",sample.replace("end\n",""),
                sample.replace("root 0 1","root 1 1"),sample.replace("1 1 2 1 1 2","1 1 3 1 1 2")):
        try:
            rows(bad,*args)
        except ValueError:
            continue
        raise ValueError("damaged transcript accepted")
    # The two surviving times at depth one have exactly the admissible span.
    check(normalize({0},[(0,1),(1,1)],1,1,2,1)=={1:(0,1)}, "endpoint lost")
    print("PASS  damaged transcripts rejected and inclusive endpoint retained")
