#!/usr/bin/env python3
"""Reproduce the finite reduction and cross-check the shorter Lean certificates."""
from __future__ import annotations
import hashlib
import json
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parents[1]
RARE = [(11, 14, 19, 34), (13, 16, 34, 36), (18, 21, 27, 44), (20, 23, 29, 48)]
ATTAIN = (21, 24, 30, 43)


def require(ok, message):
    if not ok:
        raise ValueError(message)


def first(n, end):
    """Read from the units trit, including position end."""
    r = pow(2, n, 3 ** (end + 1))
    for q in range(end + 1):
        r, d = divmod(r, 3)
        if d == 2:
            return q
    return None


def triple(i, j, l, end):
    """Compare binary powering to modular cubing of three separate factors."""
    n = 3**i + 3**j + 3**l - 1
    q = first(n, end)
    m = 3 ** (end + 1)
    u = 2
    r = (m + 1) // 2
    for h in range(l + 1):
        for pos in (i, j, l):
            if pos == h:
                r = (r * u) % m
        u = (u * u * u) % m
    word = ''.join(str(r // (3**k) % 3) for k in range(end + 1))
    i2 = word.find('2')
    require(q is not None and i2 == q, ('first', i, j, l, end, q, i2))
    require(r == pow(2, n, m), ('residue', i, j, l))
    return n, q, word


def inspect_table(path, short):
    """Read each printed row, including entries omitted in the refined argument."""
    data = {}
    skip = []
    corners = []
    witnesses = 0
    for line in path.read_text().splitlines():
        head = re.fullmatch(r'theorem \w+ : (?:Short)?(Across|Diagonal) (\d+) (\d+) := by', line)
        if head:
            moving = head[1] == 'Diagonal'
            i, j = int(head[2]), int(head[3])
        row = re.search(r'\[([0-9, ]+)\] \(by decide\)', line)
        if not row:
            continue
        vals = list(map(int, row[1].split(',')))
        require((i, j) not in data and vals[-1] <= len(vals)-1, ('tail', i, j))
        data[i, j] = vals
        special = re.search(r'rare_next (\d+)', line)
        omit = int(special[1]) if special else (6 if 'stable_end' in line else None)
        for d, delta in enumerate(vals):
            if delta == 0:
                require(i == j <= 1 and d == 0, ('zero', i, j, d))
                corners.append(3**(i+1)-1)
                continue
            q = j + delta
            _, actual, _ = triple(i, j, j+d, q)
            require(actual == q, ('entry', i, j, d, delta))
            if omit == d:
                skip.append((i, j, j+d, q))
            else:
                cap = (19 if j < 24 else 18) if short else 25
                require(1 <= delta <= cap, ('cap', i, j, d, delta))
                witnesses += 1
        i, j = i + int(moving), j + 1
    require(sorted(skip) == (RARE + [ATTAIN] if short else []), 'exception coverage')
    require(corners == [2, 8] and len(data) == 52, 'table coverage')
    require(witnesses == (298 if short else 303), 'table size')
    return data, dict(rows=len(data), witnesses=witnesses, corners=corners, separate=skip)


def records():
    lines = ['set\ti\tj\tl\tn\tq\toffset\ttrits_units_first']
    rare = []
    for j in range(24):
        for i in range(j+1):
            for d in range(26):
                l = j+d
                if i == j == l and i in (0, 1):
                    continue
                n, q, word = triple(i, j, l, j+25)
                if q-j >= 20:
                    rare.append((i,j,l,q))
                    require(d < 25, 'an exception at the truncated tail')
                lines.append(f'small\t{i}\t{j}\t{l}\t{n}\t{q}\t{q-j}\t{word}')
    require(len(lines) == 7799 and rare == RARE, 'small-case classification')
    maximizers, maxima = [], []
    j = 24
    for i in (0, 1, 2, 20, 21, 22, 23, 24):
        qs = []
        for d in range(20):
            l = j+d
            n, q, word = triple(i, j, l, j+19)
            if i < 3:
                require(j < q <= 2*j+1, 'fixed low factor')
            else:
                require(q <= 2*i+1, 'joint shift')
            if q-j == 19:
                maximizers.append((i,j,l,q))
            qs.append(q-j)
            lines.append(f'boundary\t{i}\t{j}\t{l}\t{n}\t{q}\t{q-j}\t{word}')
        maxima.append([i, max(qs)])
    require(len(lines) == 7959 and maximizers == [ATTAIN], 'boundary classification')
    require([x[1] for x in maxima] == [2, 4, 3, 7, 19, 4, 4, 6], 'boundary maxima')
    require([first(3**i-1, 12) for i in range(5)] == [None, None, None, 10, 9], 'singles')
    n = 3**20 + 3**23 + 3**29 - 1
    trits = []
    for u in range(4):
        v = n + 2*u*3**47
        require(first(v, 47) is None, 'lower digit after shift')
        trits.append(pow(2, v, 3**49)//3**48)
    require(trits == [2, 0, 1, 2], 'shorter period')
    require(all((n+1-s) % 3**21 for s in (0,1,3,9)), 'prefix separation')
    for c in range(27):
        t = (n+1) % 3**(21+c)
        require(sum(t // 3**k % 3 for k in range(21+c)) <= 3 and first(n,21+c) is None,
                ('prefix counterexample', c))
    t1, r1 = inspect_table(ROOT/'lean/FirstTwo/Table.lean', False)
    t2, r2 = inspect_table(ROOT/'lean/FirstTwo/ShortTable.lean', True)
    require(t1 == t2, 'inconsistent table values')
    body = ('\n'.join(lines)+'\n').encode()
    summary = dict(small=7798, boundary=160, high=rare, maxima=maxima,
                   equality_at_24=maximizers, extremal_exponent=n, trit_48=trits,
                   prefix_counterexamples=list(range(27)), full_table=r1, refined_table=r2,
                   cases_sha256=hashlib.sha256(body).hexdigest())
    return {'cases.tsv':body, 'cases.json':(json.dumps(summary,sort_keys=True,indent=2)+'\n').encode()}


def main():
    for name, data in records().items():
        require((ROOT/'certificates'/name).read_bytes() == data, 'certificate mismatch '+name)
    print('PASS 7798 small cases, 160 boundary cases, both 52-row tables, shift and prefix controls')


if __name__ == '__main__':
    main()
