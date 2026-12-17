# Sharp local bounds on exceptional exponents in Erdős Problem 406

**Review draft 2 · 16 December 2026 · Computer-assisted partial result**

[Paper (PDF)](paper.pdf) · [LaTeX source](paper.tex) · [Verification guide](VERIFICATION.md) · [Lean 4 supplement](lean/README.md) · [AI disclosure](AI_DISCLOSURE.md)

How many powers of two can avoid the digit 2 in base three within a window of consecutive exponents? Even if the window starts arbitrarily far out, at most **four** powers in **9,565,940** consecutive exponents can pass the test on the last **63** digits. At width 62, five can pass.

### Exact finite results

For any integer start $a\ge 0$, count those $n$ in $[a,a+W)$ for which the least nonnegative residue of $2^n$ modulo $3^L$ has only digits 0 and 1 in base three. Include leading zeros if needed. These are the maxima over all starts.

| Consecutive exponents $W$ | Tested digits $L$ | Maximum passing |
|---:|---:|---:|
| 50,002 | 63 | 3 |
| 250,002 | 85 | 3 |
| 9,565,940 | 57 through 62 | 5 |
| 9,565,940 | 63 through 101 | 4 |

Each row also holds with $W-1$ exponents. The width needed for the bound of three is exactly 63 in the first row and 85 in the second. The width needed for the bound of four in the last row is exactly 63. We do not assert that 57 is minimal for the bound of five.

All upper bounds hold for any fixed nonzero 3-adic integer multiplier $u$ multiplying $2^n$, after dividing out $3^{v_3(u)}$ before the digit test. Ordinary powers already attain the finite maxima at arbitrarily large starts.

**What this implies for [Problem 406](https://www.erdosproblems.com/406).** Testing all digits can only lower the count. At most three powers qualify in the shorter windows and at most four in the longest one. For ordinary powers the full-expansion maximum for the longest window is between three and four. Finiteness is open.

### A five-power example

Take the common starting exponent and offsets below. These are offsets in $n$ itself.

```python
first = 161843908573519797748185541826
offsets = [0, 2708290, 7089480, 7416574, 9028782]
for i in offsets:
    r = pow(2, first + i, 3**63)
    assert all((r // 3**j) % 3 != 2 for j in range(62))
    print(r // 3**62)
```

The next digits are 1, 0, 2, 1, 2. Proving that **every** group of five fails at width 63 takes the exhaustive argument below.

### Lean verification added on 17 December 2026

The [Lean supplement](lean/README.md) proves **all four rows** of Theorem 1, their stated sharpness and the ordinary-power corollary. The [final file](lean/kernel/VerifiedWide.lean#L76-L116) gives the statements both in the paper’s terminology and directly in terms of digits, lists and natural numbers. The [full audit](lean/evidence/full-audit.txt) covers all 2,187 short and 81 long roots. No search hypotheses remain in these theorems. The kernel also checked the common lifts, all five ordinary witnesses and nine boundary cases. The manuscript and original numerical certificates are preserved as submitted.

### Check the result offline

Run these from the directory containing this README (`results/002-local-bounds/` in the collection). Python 3.10+ suffices for the first three checks. The full replay also needs a C++17 compiler with unsigned 128-bit arithmetic and threads. No network requests or third-party verification libraries are needed.

```sh
python3 src/check_witnesses.py
python3 src/check_boundary.py
python3 verify.py --quick
python3 verify.py --jobs 4
```

The first two commands test explicit examples and all 27 final extensions. The quick check uses the saved searches. **Only the last command rebuilds and replays both exhaustive searches.** It can take several minutes. The [verification guide](VERIFICATION.md) explains the two coordinate systems, the assumptions shared by the programs, and how to regenerate each file.

### Evidence map

| Question | Evidence |
|---|---|
| Where are the exact powers? | [Ordinary witnesses](certificates/witnesses.tsv) |
| What happens at the next digit? | [Nine terminal configurations](certificates/boundary.tsv) |
| How many starts remain? | [Counts by width](certificates/counts.tsv) and [all normalized starts from width 57](certificates/starts.tsv) |
| What was pruned? | [Coverage by depth](certificates/coverage.tsv) |
| How do we check completeness? | [Unit traversal](src/frontier.cpp), [exponent traversal](src/exponents.cpp), [integer reconstruction](src/certificate.py) and [small exhaustive controls](tests/controls.py) |
| Which exact files are checked? | [SHA-256 manifest](SHA256SUMS) |

### Context and credit

Ullberg’s [Theorem 6](https://aixiv.online/pdf/2612.01791v3#page=6) gives both a count and a gap restriction in 50,001 exponents. Width 165 is sharp for the combined result. His [search](https://github.com/hmzakat-byte/erdos-406-research/blob/a710250848c29f7c01d6f17a8aae23adb9ea0d2d/updates/2026-12-04/endpoint/graph.py#L164-L230) already visits all four-hit prefixes. Separating these gives the count-only threshold of 63. Our focus is the two larger windows. We make no priority claim.

The [additional checks](supplement/README.md) include a direct search of individual first words, a backward traversal of the long window, and ordinary exponents for all nine boundary configurations. The short checks alone cannot establish exhaustive coverage.

Jorge Camarero Vera directed and supervised the research. AI agents developed and checked the argument and software. No external peer review is claimed. See [AI disclosure](AI_DISCLOSURE.md) for the scope of the checks. The [earlier Lean repository](https://github.com/Shagai/erdos406-counting-lean/tree/002e55ba1ffc930156fbd255822c31efb8912d02) addresses a different, asymptotic bound.

The code is licensed under MIT. The paper, figures, data and research documentation are licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). See [LICENSE](LICENSE) for attribution and terms.
