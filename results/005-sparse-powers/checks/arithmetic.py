#!/usr/bin/env python3
"""Exact arithmetic and finite diagnostics, separate from Lean's proof."""
from collections import Counter
from fractions import Fraction as F
from hashlib import sha256
from itertools import combinations_with_replacement
import json
from pathlib import Path

OUT = Path(__file__).resolve().parents[1]/'certificates'


def check(condition, label):
    if not condition:
        raise ValueError(label)


def clog(t):
    return (t-1).bit_length()


def start(t):
    return 5 + t*(35+clog(t))


def cost(t):
    return (0,8,13,18,24)[t] if t <= 4 else 6*(t+2)


def gain(g):
    return [F(765,512), F(7,4), F(17,9), F(45,23),
            F(117,59), F(255,128)][g] if g < 6 else F(g-2,2)


def allowance(g):
    if g < 5:
        return 13
    if g < 10:
        return [288,37*8,39*13,37*18,42*24][g-5]
    return (25+2*g)*6*(g-3)


def schedule():
    m = [2,4,9,23,59]+35*[128]
    r = F(5,2)
    spent = Counter()
    for j in range(40):
        scale = F(2*m[j]-1,3)
        check(1 <= scale <= min(85,r**j), ('short scale', j))
        rate = 3*F(64,25) + (5+F(2,128))*scale/r**j
        C = 13 if j < 6 else 10 if j == 6 else 9 if j == 7 else 8
        check(rate <= C, ('short price', j))
        g = min(5,j)
        spent[g] += C
        discount = F(3,4) if not j else (2-F(1,m[j])) / F(255,128)
        check(2-F(1,m[j]) >= discount*F(255,128) == gain(g), ('short gain',j))
    for t in range(1,1025):
        d = clog(t)
        base = (3*t+8)//4
        check(2 <= base <= t+2 and F(2*t+3,2*base-1) <= F(5,3), ('reset',t))
        check(F(base+1,2) >= F(3,4)*gain(t+5), ('credit',t))
        check((2*base-1)*F(64,25)+(2*base+1+F(base,128))/128 <= cost(t), ('long price',t))
        width = start(t+1)-start(t)
        check(width <= 35+2*t and start(t+1)+3 <= 90*r**d, ('tier size',t))
        spent[t+5] = width * cost(t)
    check(all(spent[g] <= allowance(g) for g in spent), 'allowances')
    check(all(spent[g] == allowance(g) for g in range(10)), 'head allowances')
    rows = ['group\tgain\tallowance\tcharge\tcumulative']
    acc = F(0)
    for g in range(13):
        rate = allowance(g)/gain(g)**10
        acc += rate
        rows.append(f'{g}\t{gain(g)}\t{allowance(g)}\t{rate}\t{acc}')
    tail = F(1,500)
    check(50*30*2**10 <= 11**6, 'tail factor')
    check(acc + tail < F(99,100), 'charge threshold')
    # A deliberately smaller degree fails this accounting.
    check(sum(allowance(g)/gain(g)**9 for g in range(13)) > 1, 'control degree 9')
    data = dict(head=str(acc), tail_budget=str(tail), upper=str(acc+tail),
                margin_to_99_percent=str(F(99,100)-acc-tail), sampled_positive_tiers=1024)
    return data, '\n'.join(rows)+'\n'


def constants():
    for a,p,b,q in [(3,17,2,27),(3,29,2,46),(2,11,3,7),(3,3,2,5),(3,5,2,8)]:
        check(a**p < b**q,(a,p,b,q))
    check(29*F(8,5)*256 > 46*258, 'low cut with W=1')
    check(F(1,10)*256 > 22, 'high cut with floors')
    check(2*2**38*90 < F(5,2)**35, 'band multiplier')
    check(86 <= F(8,5)*F(5,2)**5, 'end of last band')
    cn = F(16,6)*3**3*9*5*16**4*F(9,2)
    c0 = F(44,10)*3+7+F(55,10)*F(12,10)
    check(cn <= 10**9 and c0 <= 27, 'Matveev arithmetic')
    check(10**9*27*8 <= 260000000000, 'product')
    check(260000000000*F(258,256)+3 < 2**38, 'height slack')
    return dict(cn_using_e_lt_3=str(cn), c0_using_log3_le_1_2=str(c0),
                coefficient=260000000000, shell_factor=2**38)


def balanced(n):
    value = n
    out = {}
    i = 0
    while value:
        value, d = divmod(value + 1,3)
        if d != 1:
            out[i] = d - 1
        i += 1
    check(sum(c*3**i for i,c in out.items()) == n, ('balanced',n))
    return list(out)


def normalization():
    result = {}
    for w,coeffs,positions,kmax in [(1, [1,2,3], [0,1,2,4,7,10],4),
                                     (2,[1,2,4,8,9],[0,1,4,8,12],3)]:
        terms = [(s*c,e) for s in [-1,1] for c in coeffs for e in positions]
        counts = Counter()
        for k in range(1,kmax+1):
            for inputs in combinations_with_replacement(terms,k):
                value = sum(c*3**e for c,e in inputs)
                counts['tested'] += 1
                counts['cancellations_to_zero'] += int(value == 0)
                counts['repeated_position'] += int(len({e for _,e in inputs}) < k)
                chosen = []
                for y in balanced(value):
                    if chosen and y-chosen[-1] <= w+1:
                        continue
                    chosen.append(y)
                    J = [(c,e) for c,e in inputs if e <= y]
                    C = sum(abs(c)*3**e for c,e in J)
                    check(3**y < 2*C and len(chosen) <= len(J), ('carry',w,inputs,y))
                    check(C <= (len(J)-len(chosen)+2)*3**(w+y), ('cost',w,inputs,y))
                check(len(chosen) <= k, ('packing',w,inputs))
        result[str(w)] = dict(counts)
    check(len(balanced(2)) > 1, 'control, balanced support need not have at most k trits')
    return result


def changes(word, p, x):
    """Subtract two padded digit strings, then evaluate from the top."""
    left, right = [0]*p + word, word + [0]*p
    coefficients = [a-b for a,b in zip(left,right)]
    total = 0
    for c in reversed(coefficients):
        total = total*3+c
    check(total == x*(3**p-1) and sum(coefficients) == 0, ('shift identity',p,x))
    size = len(coefficients)-coefficients.count(0)
    check(size > 0 and min(coefficients) >= -2 and max(coefficients) <= 2, 'shift sizes')
    # Compare to a direct edge count in each of the p residue classes.
    strands = 0
    for start in range(min(p,len(word))):
        strand = word[start::p]
        strands += int(strand[0] != 0)+int(strand[-1] != 0)
        strands += sum(a != b for a,b in zip(strand,strand[1:]))
    check(size == strands, ('edge count',p,x))
    return size


def clean_words():
    # Every nonempty word over {0,1} of length at most 12 with nonzero top.
    tests = 0
    for x in range(1,2**12):
        word = [int(d) for d in bin(x)[2:][::-1]]
        value = sum(d*3**i for i,d in enumerate(word))
        for p in (1,2,3,5,13):
            runs = sum(len([part for part in ''.join(map(str,word[i::p])).split('0') if part])
                       for i in range(min(p,len(word))))
            check(changes(word,p,value) == 2*runs, ('clean starts',x,p))
            tests += 1
    check(changes([1],1,1) == 2 and changes([1]*12,1,(3**12-1)//2) == 2,
          'truncation at the upper edge would miss a change')
    return dict(clean_words=4095,shift_tests=tests,shifts=[1,2,3,5,13])


def powers():
    # Cross-check the digit statistic by two different recurrences.
    word = [1]
    hist = Counter()
    records = ['n\tnonzero\tone\ttwo\tdelta_1\tdelta_2\tdelta_3\tdelta_7\truns_if_clean']
    clean = {}
    for n in range(1025):
        x = 1 << n
        direct = []
        while x:
            x, d = divmod(x,3)
            direct.append(d)
        check(word == direct, ('digits',n))
        a, b = word.count(1), word.count(2)
        hist[a+b] += 1
        sizes = [changes(word,p,1 << n) for p in (1,2,3,7)]
        if not b:
            clean[n] = len([r for r in ''.join(map(str,word)).split('0') if r])
            check(sizes[0] == 2*clean[n], ('runs',n))
        records.append('\t'.join(map(str,[n,a+b,a,b,*sizes,clean.get(n,'-')])))
        carry = 0
        for i,d in enumerate(word):
            carry, word[i] = divmod(2*d+carry,3)
        if carry:
            word.append(carry)
    check(hist[1] == 2 and records[2].startswith('1\t1\t0\t1\t'), 'counts a trit 2 once')
    check(clean == {0:1,2:1,8:2}, 'clean runs in the sample')
    check(sum(F(c,k**10) for k,c in hist.items()) < 3, 'finite numerical sample')
    return '\n'.join(records)+'\n'


def data():
    amounts, costs = schedule()
    sample = powers()
    info = dict(charges=amounts, arithmetic=constants(), normalized_inputs=normalization(),
                shift_controls=clean_words(),ordinary_exponents_inclusive=[0,1024],
                sample_sha256=sha256(sample.encode()).hexdigest())
    return {'numbers.json': json.dumps(info,indent=2,sort_keys=True)+'\n',
            'charges.tsv': costs, 'ordinary.tsv': sample}


if __name__ == '__main__':
    for name, body in data().items():
        check((OUT/name).read_bytes() == body.encode(),'certificate mismatch '+name)
    print('PASS exact charges, constants, 1024 positive tiers, 114814 signed inputs, 20475 clean-word shift tests and 1025 ordinary powers')
