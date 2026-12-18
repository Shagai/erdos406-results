# Binomial descent for powers of two with ternary digits 0 and 1

**Erdős problem 406 · Result VI · Partial result · 18 December 2026**

[Jorge Camarero Vera, research direction and supervision](AI_DISCLOSURE.md)

[Read the five-page paper](paper/binomial-descent.pdf) · [Inspect the twelve theorem statements](lean/Contracts.lean) · [Reproduce the verification](VERIFICATION.md) · [Read the run record](certificates/RUN.md)

## What the theorem says

Call an integer clean when each of its ternary digits is 0 or 1. The clean powers up to $2^8$ are $1,4,256$. Suppose **$n$ is the least exponent greater than 8** with $2^n$ clean. Then $n>16$ and

$$
  3\mid\binom{2^n}{m\,2^{n-14}}\qquad(1\leq m<16384).
$$

These are 16,383 interior positions in Pascal's triangle. Write $2^n$ as a sum of distinct powers of three. **No nonempty proper subset of those powers sums to a multiple of $2^{n-14}$.** The empty and full subsets are excluded. The coefficients at the two endpoints equal one.

The underlying descent works without minimality. If $n\ge 8$, $2^n$ is clean and some interior coefficient in row $2^n$ is nonzero modulo three with binary valuation at most 14, then either $2^{n-2}$ or $2^{n-8}$ is clean. Here the binary valuation is the exponent of 2 dividing the coefficient.

At $n=8$, choosing just the units digit of $256=100111_3$ gives the coefficient $\binom{256}{1}=256$. Division by 4 gives $64=2101_3$, which has a 2. Division by 256 gives 1. This is a genuine use of the second possibility.

**Scope.** The descent holds for arbitrary exponent size. The result gives a necessary condition on a hypothetical least further exponent. It supplies no such exponent, no guarantee that an interior coefficient survives, no improvement to a finite search range and no proof of finiteness. We make no claim of optimality for 14 or of priority.

## How the certificate works

1. Lucas's theorem translates nonvanishing modulo three into choosing some of the ones of a clean ternary word. A binary valuation identity restricts the choice to fractions with denominator $2^{14}$.
2. Complementing a choice leaves 8,192 numerators. For each numerator, removing the last digits of the total and the choice updates a bounded state. Every finite solution returns to the starting state. Induction on the word handles **every length**.
3. For 8,180 numerators a positive return is impossible. The other twelve certificates force a clean quotient by 4 or 256, or a nontrivial odd divisor of the total. The last alternative is impossible for a power of two. For a general clean total it is essential.
4. For the least new exponent the two smaller exponents would both be greater than 8. Either contradicts minimality. The paper explains the small cases and the induction, including worked paths for $m=1$ and $m=4096$.

## Contents

| Path | Purpose |
|---|---|
| [paper](paper/) | PDF, LaTeX source, vector drawing and build script |
| [lean](lean/) | Standalone Lake project with a pinned toolchain and dependency manifest |
| [Core](lean/BinomialDescent/Core.lean) and [Certificate](lean/BinomialDescent/Certificate.lean) | Digit relation, induction and soundness of each certificate type |
| [Table](lean/BinomialDescent/Table.lean) | All 8,192 explicit records, 256 reduction proofs and their interval joins |
| [Descent](lean/BinomialDescent/Descent.lean) and [Main](lean/BinomialDescent/Main.lean) | Binary valuation, symmetry, exclusion of small exponents and descent |
| [Ordinary](lean/BinomialDescent/Ordinary.lean) and [Subsets](lean/BinomialDescent/Subsets.lean) | Ordinary digit lists, the exact grid and finite subset sums |
| [Contracts](lean/Contracts.lean) and [Audit](lean/Audit.lean) | Public statements and separate audit program |
| [checks](checks/) and [verify.py](verify.py) | Table generation, second calculation, examples, source build and full verification |
| [Index](certificates/records.csv) | All 8,192 numerators, source lines and twelve positive examples |
| [Direct check](certificates/finite.json) | Exhaustive arithmetic comparison through 27 digits, separate from the Lean proof |
| [certificates](certificates/) | Machine-readable evidence and replay instructions |
| [SHA256SUMS](SHA256SUMS) | File integrity manifest |
| [AI disclosure](AI_DISCLOSURE.md) and [license](LICENSE) | Contributions and license terms |

## First check

From this directory, with Python 3.10 or later, run

```sh
python3 -IB verify.py --quick
```

This checks the supplied hashes, recalculates the fractions and examples, and regenerates the table byte for byte. For the **Lean proof and axiom audit**, follow [VERIFICATION.md](VERIFICATION.md). The archive contains all project sources. Lean, Mathlib and external dependencies are pinned and supplied separately. All project sources needed for this result are included here.
