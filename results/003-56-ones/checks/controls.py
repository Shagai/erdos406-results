"""Reference checks on the four-length program using unbounded integers."""
from math import lcm
from pathlib import Path
from random import Random
from subprocess import run
from sys import argv

if not __debug__:
    raise ValueError("run with assertions")

ROOT = Path(__file__).resolve().parent
R = {72: 70607251260, 78: 27032094180, 54: 53003160, 108: 30769400156463619560}
P, Q = 3**13, 3**19
H = 2*3**12
L = lcm(R[72], R[78])
J = lcm(L, R[54])
END = J*729*757
rng = Random(406601)


def trits(n):
    while n:
        n, digit = divmod(n, 3)
        yield digit


def score(x, d):
    # No use of the C++ rotation recurrence.
    a = list(trits(x))
    return [sum(t*3**((i+j) % d) for i, t in enumerate(a)) for j in range(d)]


def joint(xs, d):
    total = sum(map(max, zip(*(score(x, d) for x in xs))))
    cost, rem = divmod(2*total, 3**d-1)
    assert not rem
    return cost


def periods():
    assert [n for n in range(31) if 2 not in trits(1 << n)] == [0, 2, 8]
    assert 2**31 > Q and pow(2, H, P) == pow(2, J*729, Q) == 1
    for k, r in R.items():
        assert pow(2, r+8, 3**k-1) == 256
    assert R[72] % H == 0 and R[72]//H == 66430
    assert L//R[72] == 22607 and J//L == 1558
    assert END == lcm(*R.values(), H, 2*3**18)
    assert sum(2 not in trits(pow(2, n, P)) for n in range(0, H, 2)) == 4096
    print("small n, periods, lcm, clean prefixes passed", END)


def witness(cap):
    lines = (ROOT/f"rot{cap}.txt").read_text().splitlines()
    minimum, a = [int(lines[-2].split()[i]) for i in (-3, -1)]
    assert 0 <= a < END and a % 2 == 0
    e = a + END
    for h in (13, 19):
        b = pow(2, a, 3**h)
        assert 2 not in trits(b)
        s = sum(trits(b))
        def tail(k):
            m = 3**k-1
            return (pow(2, e, m) - b) % m or m
        x, y, z, u = map(tail, R)
        h6 = joint([x, y, z], 6)
        h18 = joint([x, z], 18)
        assert max(sum(trits(t)) for t in (x, y, z)) <= h6
        assert max(h6, h18) + s <= cap
        if h == 19:
            assert s+sum(trits(u)) == minimum > cap
        print("witness", cap, "prefix", h, b, "costs incl. prefix",
              s+h6, s+h18, s+sum(trits(u)))


def run_probe(exe):
    commands, cases = [], []
    for k in R:
        s = 3 if k == 108 else 2
        b, m = 3**(k//s), 3**k-1
        edges = [0, 1, 2, b-1, b, b+1, m-b, m-2, m-1, m]
        if s == 3:
            edges += [b*b, b*b+1, b*b-1]
        def spread(x):
            return [x//b**i % b for i in range(s)]
        for i in range(len(edges)**2 + 1024):
            if i < len(edges)**2:
                x, y = edges[i//len(edges)], edges[i%len(edges)]
                low = [0, 1, 2, P-1, Q-1, min(x, Q-1)][i%6]
                n = [0, 1, 8, R[k]+8, END, END*2-1][i%6]
            else:
                x, y = rng.randrange(m+1), rng.randrange(m+1)
                low, n = rng.randrange(Q), rng.randrange(2*END)
            commands.append(" ".join(map(str, [k, *spread(x), *spread(y), low, n>>64, n%(1<<64)])))
            cases.append((k, s, b, m, x, y, low, n))
    out = run([exe], input="\n".join(commands)+"\n", text=True,
              stdout=-1, check=True).stdout.splitlines()
    assert len(cases) == len(out)
    for data, row in zip(cases, out):
        k, s, b, m, x, y, low, n = data
        vals = iter(map(int, row.split()))
        def word():
            z = sum(next(vals)*b**i for i in range(s))
            assert 0 <= z <= m and sum(trits(z)) == next(vals)
            return z
        assert word() % m == x*y % m
        assert word() == ((x-low) % m or m)
        assert word() % m == pow(2, n, m)
        expected = score(x, 6) + (score(x, 18) if k%18 == 0 else [])
        assert list(vals) == expected + [k]
    print("rotations, products, positive subtraction, powers and masses passed", len(cases))


if __name__ == "__main__":
    periods()
    for cap in (52, 54):
        witness(cap)
    run_probe(argv[1])
