"""Check all choices through 27 ternary positions by splitting the digits in two.

The search uses ordinary integer congruences and position masks only.
The certificate index is opened after enumeration.
"""
import csv
import json
from collections import defaultdict
from itertools import product
from pathlib import Path

Q = 16384
PACKAGE = Path(__file__).resolve().parents[1]


def check(ok, detail):
    if not ok:
        raise ValueError(detail)


def masks(length):
    values = [0]
    for j in range(length):
        values += [v + 3**j for v in values]
    return values, {v:i for i,v in enumerate(values)}


def clean(u):
    while u:
        u, r = divmod(u, 3)
        if r == 2:
            return False
    return True


def search(lo, hi):
    base = 3**lo
    low, lowmask = masks(lo)
    high, highmask = masks(hi)
    check(len(low) == len(lowmask) == 2**lo and len(high) == len(highmask) == 2**hi,
          'mask collision')
    stats, matches = {}, {}
    # Write m/Q = a/q in lowest terms. All denominators are powers of two.
    for h in range(1, 15):
        q = 1 << h
        qi = pow(q, -1, base)
        byres = defaultdict(list)
        for mask, u in enumerate(high):
            byres[u % q].append((u, mask))
        for a in range(1, q//2 + 1, 2):
            m = a*(Q//q)
            ai = pow(a, -1, q)
            mult = (a*qi) % base
            totals = []
            trials = survived = zeros = 0
            # U = u + base*v, A = x + base*y. For each u, x is uniquely
            # determined in [0,base) because q is invertible mod base.
            for um, u in enumerate(low):
                x = (mult*u) % base
                xm = lowmask.get(x)
                if xm is None or xm & ~um:
                    continue
                survived += 1
                k = (q*x-a*u)//base
                # q*y = a*v - k. Invert a mod q to gather every high part.
                for v, vm in byres.get((ai*k) % q, ()):
                    trials += 1
                    y = (a*v-k)//q
                    ym = highmask.get(y)
                    if ym is None or ym & ~vm:
                        continue
                    U, A = u+base*v, x+base*y
                    check(Q*A == m*U and 2*A <= U, (m,U,A))
                    if U:
                        check(A > 0, (m,U,A))
                        totals.append(U)
                    else:
                        check(A == 0, 'zero value')
                        zeros += 1
            check(m not in stats and zeros == 1, m)
            stats[m] = (survived, trials, len(totals))
            if totals:
                minimum = min(totals)
                check(all(t % minimum == 0 and clean(t//minimum) for t in totals), m)
                matches[m] = dict(least_positive_U=minimum, choice_A=minimum*m//Q,
                                  positive_pairs=len(totals))
    check(set(stats) == set(range(1, Q//2+1)), 'numerator gap')
    return stats, matches


def direct(length):
    # Each position is empty, skipped or selected. No splitting or masks.
    results = defaultdict(list)
    for word in product(range(3), repeat=length):
        u = sum(3**i for i,t in enumerate(word) if t)
        a = sum(3**i for i,t in enumerate(word) if t == 2)
        if a and 2*a <= u and Q*a % u == 0:
            results[Q*a//u].append((u,a))
    return {m:dict(least_positive_U=min(pairs)[0], choice_A=min(pairs)[1],
                   positive_pairs=len(pairs)) for m,pairs in results.items()}


def main():
    check(search(4,4)[1] == direct(8), 'small exhaustive comparison')
    lo, hi = 13, 14
    stats, found = search(lo,hi)
    with (PACKAGE/'certificates/records.csv').open() as f:
        index = list(csv.DictReader(f))
    check(len(index) == Q//2, 'index size')
    for m, row in enumerate(index, 1):
        check(int(row['m']) == m and (row['kind'] == 'block') == (m in found), m)
        if m in found:
            U, A = found[m]['least_positive_U'], found[m]['choice_A']
            check((U,A) == (int(row['example_U']),int(row['example_A'])), m)
            if row['odd_divisor']:
                d = int(row['odd_divisor'])
                check(d > 1 and d%2 == 1 and U%d == 0, m)
            else:
                check(U in {4,256}, m)
    check(len(found) == 12, 'positive cases')
    print(json.dumps(dict(
        direct_eight_digit_comparison=True, direct_words=3**8,
        digits=lo+hi, lower_width=lo, upper_width=hi, numerators=len(stats),
        low_totals_per_numerator=2**lo, high_totals_per_numerator=2**hi,
        low_tests=len(stats)*2**lo, low_inclusions=sum(r[0] for r in stats.values()),
        high_inclusion_tests=sum(r[1] for r in stats.values()),
        positive_half_grid_pairs=sum(r[2] for r in stats.values()),
        positive_cases={m:found[m] for m in sorted(found)}, match_with_index=True,
        scope='Finite test only, including every allowed total of up to 27 ternary digits'
    ), indent=2))


if __name__ == '__main__':
    main()
