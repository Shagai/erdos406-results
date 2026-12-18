"""Small examples and arithmetic in the paper. Does not import the table generator."""
from math import comb


def require(ok, label):
    if not ok:
        raise ValueError(label)


def digits(n):
    out = []
    while n:
        n, d = divmod(n, 3)
        out.append(d)
    return out


def picked(n, j):
    """Lucas when the total has digits 0,1. Never materialize huge binomials."""
    return 0 <= j <= n and 2 not in digits(n) and all(
        j//3**i % 3 <= d for i, d in enumerate(digits(n)))


def main():
    q = 16384
    earlier = [n for n in range(9) if 2 not in digits(2**n)]
    require(earlier == [0, 2, 8], 'known exponents')
    print('clean exponents through 8', earlier)
    print('n   N=2^n    ternary     index of lowest 2 (units at 0)')
    for n in range(9, 17):
        ds = digits(2**n)
        require(2 in ds, n)
        print(n, 2**n, ''.join(map(str, reversed(ds))), ds.index(2))
    for n in (0, 2, 8):
        N = 2**n
        require(2 not in digits(N), n)
        require(comb(N, 0) == comb(N, N) == 1, 'endpoints')
        js = [j for j in range(1, N) if comb(N, j) % 3]
        expect = [j for j in range(1, N) if picked(N, j)]
        require(js == expect, n)
        print('exponent', n, 'interior choices', js)
    # 256 = 1+3+9+243. Taking 1 gives a descent by 8, but not by 2.
    require(comb(256, 1) % 3 == 1 and 2 in digits(64), 'necessity of the second option')
    print('n=8, j=1 gives 256 mod 3 = 1. The quotient 64 has a digit 2.')
    # A closed walk through states 4096 and 12288 reads the chosen units
    # digit of 4 first, then its unchosen trit 1 at position 1.
    z = 4096
    path = [z]
    for r in (q, 0):
        z, rem = divmod(z + 2*r, 3)
        require(not rem and 0 < z < q, 'transition')
        path.append(z)
    require(path == [4096,12288,4096], 'return')
    print('q=16384, m=4096. States', path)
    # The three-state forward certificate on page 4.
    edges = sorted((z, (z+2*r)//3) for z in (1,10923,3641) for r in (0,1,q)
                   if (z+2*r)%3 == 0)
    require(edges == [(1,1), (1,10923), (10923,3641)], 'unit numerator')
    print('m=1, all edges', edges)
    # A counterexample to omitting the odd-divisor option for arbitrary totals.
    u = 358012343
    n, j = 8192*u, 303*u
    require(n == 2932837113856 and j == 108477739929, 'decimal values')
    require(q*j == 606*n and picked(n, j) and n % u == 0 and u % 2, 'odd example')
    require(all(n % d == 0 and 2 in digits(n//d) for d in (4,256)), 'dirty quotients')
    print('m=606, N=', n, 'A=', j, 'odd divisor', u)
    print('PASS small powers, boundary indices, two-state return and odd-divisor example')


if __name__ == '__main__':
    main()
