"""Independent carry relation, reversed long division, and finite controls."""
from collections import defaultdict
from hashlib import sha256
from math import comb
from fractions import Fraction

if not __debug__:
    raise RuntimeError("Run this checker without -O")



def transitions(q, m):
    # (q-m)A - mB = 0, A=j, B=N-j, ternary digits disjoint.
    # Each forward path reads least significant pairs first.
    rev = defaultdict(list)
    todo = [0]
    reached = {0}
    while todo:
        c = todo.pop()
        for b, w in [(0, 0), (q - m, 1), (-m, 1)]:
            d, rem = divmod(c + b, 3)
            if rem:
                continue
            assert -m <= 2 * d <= q - m
            rev[d].append((c, w))
            if d not in reached:
                reached.add(d)
                todo.append(d)
    return rev, len(reached)


def divide(rev, u):
    # Only paths from zero in the reversed graph can occur in a finite word.
    # All their endpoints are also reachable in the forward direction.
    todo = [(0, 0)]
    reached = set(todo)
    positive = forbidden = False
    remainders = set()
    while todo:
        d, r = todo.pop()
        if d == 0:
            remainders.add(r)
        for c, w in rev[d]:
            t, s = divmod(3 * r + w, u)
            positive |= bool(w)
            forbidden |= t == 2
            if (c, s) not in reached:
                reached.add((c, s))
                todo.append((c, s))
    return positive, not forbidden and remainders == {0}, len(reached)


def block(rev):
    # Every reverse step has a known continuation to 0 by construction.
    edges = rev[0].copy()
    edges.remove((0, 0))
    if not edges:
        return 0, 0
    assert len(edges) == 1
    seen = {0}
    c, a = edges[0]
    assert a == 1
    while c != 0:
        assert c not in seen
        seen.add(c)
        assert len(rev[c]) == 1
        c, w = rev[c][0]
        a = 3 * a + w
    return a, len(seen)


def strata():
    possible = set()
    digest = sha256()
    total = exceptional = 0
    for h in range(1, 15):
        q = 1 << h
        reached = 0
        for m in range(1, q // 2 + 1, 2):
            rev, count = transitions(q, m)
            reached += count
            total += 1
            a, q4, n4 = divide(rev, 4)
            b, q256, n256 = divide(rev, 256)
            assert a == b
            record = (q, m, count, a, q4, q256, n4, n256)
            digest.update((str(record) + '\n').encode())
            if a:
                z, width = block(rev)
                assert z % q == 0 and clean(z)
                assert clean(z * m // q) and clean(z * (q - m) // q)
                odd = z >> v2(z)
                print('productive', record, 'block', z, 'length', width, 'odd', odd)
                if odd == 1:
                    assert (z, width) in ((4, 2), (256, 6))
                    assert q4 if z == 4 else q256
                    possible.add(Fraction(m, q))
                else:
                    exceptional += 1
                    assert odd > 1 and z % odd == 0
            else:
                assert block(rev) == (0, 0)
        print('depth', h, 'sum of forward state counts', reached)
    assert total == 8192
    assert exceptional == 4
    assert possible == {Fraction(1, 4)} | {
        Fraction(u, 256) for u in (1, 3, 4, 9, 10, 12, 13)}
    print('reduced fractions', total, 'productive', len(possible) + exceptional,
          'odd factor', exceptional)
    print('ordered record digest', digest.hexdigest())


def clean(a):
    while a:
        a, t = divmod(a, 3)
        if t == 2:
            return False
    return True


def v2(a):
    assert a > 0
    return (a & -a).bit_length() - 1


def finite():
    tested = 0
    for n in range(12):
        N = 2**n
        hits = []
        for j in range(1, N):
            t = comb(N, j)
            v = v2(t)
            assert v + v2(j) == n
            assert all((v <= h) == ((2**h * j) % N == 0)
                       == (j % (2**max(n - h, 0)) == 0)
                       for h in range(16))
            if clean(N):
                assert (t % 3 != 0) == (clean(j) and clean(N - j)
                                          and all((j // 3**i) % 3 +
                                                  ((N - j) // 3**i) % 3 <= 1
                                                  for i in range(N.bit_length())))
                if v <= 14 and t % 3 != 0:
                    hits.append(j)
                    if n >= 8:
                        assert clean(2**(n - 2)) or clean(2**(n - 8))
            tested += 1
        if clean(N):
            print('true power n', n, 'selected', hits)
    assert all(not clean(2**n) for n in range(9, 17))
    assert not clean(2**6) and clean(2**0)
    # A dirty input 2^9 has selected j=1 and both proposed descendants dirty.
    assert not clean(512) and not clean(128) and not clean(2)
    assert comb(512, 1) % 3 and v2(comb(512, 1)) <= 14
    # Truncating n-h is necessary. At n=8 all interior indices are covered.
    assert comb(256, 1) % 3 and v2(comb(256, 1)) == 8
    # A solitary clean prefix does not ensure a completed positive word.
    rev, count = transitions(8, 3)
    assert count > 1 and not divide(rev, 4)[0]
    # Exact large v2 by counting trailing multiples in factorials.
    def legendre(a):
        return sum(a >> k for k in range(1, a.bit_length()))
    for n in (14, 15, 37, 1024):
        N = 1 << n
        for h in (1, 7, 13, 14, 15, n):
            if h > n:
                continue
            for j in (N >> h, N - (N >> h)):
                assert legendre(N) - legendre(N-j) - legendre(j) == h
                assert (h <= 14) == (j % (1 << (n-14)) == 0)
    # A long accepted word allowing an odd factor.
    V = 1 + 3**4096
    assert clean(256 * V) and clean(V) and clean(255 * V)
    print('direct binomial coefficients', tested, 'negative and long controls passed')


if __name__ == '__main__':
    strata()
    finite()
