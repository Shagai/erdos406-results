# Sharp finite intersection dimensions for multiplicative translates of the 3-adic Cantor set

**Submission VII · Partial result for Erdős #406 · 18 December 2026**

Jorge Camarero Vera directed and supervised the research. The [AI disclosure](AI_DISCLOSURE.md) records the roles in the mathematics, writing and verification.

[Reading guide, 3 pages](paper/reading-guide.pdf) · [Paper, 49 pages](paper/cantor-intersections.pdf) · [Lean statements](lean/Contracts.lean) · [Verification guide](VERIFICATION.md) · [Local run record](certificates/RUN.md)

## How far apart must two starts be?

Write a power of two in base three. Call it clean if its digits are all 0 or 1. The three known examples are $1$, $4$ and $256$, with exponents $0$, $2$ and $8$. Suppose $e$ and $f$ are two different starting exponents for that same pattern, so the powers at $e,e+2,e+8$ and at $f,f+2,f+8$ are all clean. Then

$$
|f-e|\ge158{,}750{,}993{,}124.
$$

This applies to windows arbitrarily far from the origin. It leaves open whether the pattern ever repeats and whether there are only finitely many individual clean powers.

For the statement in ordinary digits, see [`Strict.digits`](lean/Strict.lean). For the geometric maximum, see [`Maximum.sharp`](lean/Maximum.lean). Both use Mathlib definitions directly. The separate large-family extension in Theorem D has a written proof and finite checks.

## The finite maximum

Let $\mathcal C$ consist of the 3-adic integers with digits in $\{0,1\}$. Take $J$ distinct slopes $A_i\in1+3\mathbb Z_3$ and any offsets $b_i\in\mathbb Z_3$. Consider the set of inputs $x$ for which every $A_ix+b_i$ belongs to $\mathcal C$.

For $2\le J\le6$, the largest possible Hausdorff dimension is $\beta_{J-1}$. Put

$$
(\lambda_d^2-2)\lambda_d^{2d-1}=1,\qquad
\lambda_d>\sqrt2,\qquad \beta_d=\log_3\lambda_d.
$$

| Tests $J$ | Maximum, rounded to nine decimals | An attaining family of slopes |
| ---: | ---: | --- |
| 2 | 0.438017879 | 1, 4 |
| 3 | 0.376850634 | 1, 4, 28 |
| 4 | 0.347934471 | 1, 4, 10, 13 |
| 5 | 0.332743616 | 1, 4, 28, 244, 2188 |
| 6 | 0.324564761 | 1, 4, 28, 244, 2188, 19684 |

The same maxima hold for packing, upper box and Assouad dimensions. Zero offsets suffice to attain them. When $V_J$ is the countable union over positive integer multipliers congruent to $1\bmod3$, including $1$, its Hausdorff and packing dimensions equal the displayed maximum. Other unit classes require care because $-1/2-x$ complements the digits of $x$. See §1b.

The key estimate holds inside every cylinder. If $M$ is the largest 3-adic valuation of a difference between slopes, there are at most $2^M\lambda_{J-1}^n$ occupied descendants $n$ levels deeper. A split in the input tree prevents one of the children from splitting at certain later positions. Marking these positions reduces the problem to counting sets of integers avoiding specified distances. When two pairs of slopes split at the same level, the two sides of an input fork face a further joint restriction. Sections 14f–14j give this step, including a counterexample to a stronger rule.

## Consequences for Erdős #406

Let $S$ be a finite set of nonnegative shifts containing zero. A start is a nonnegative exponent $e$ with $2^{e+s}x\in\mathcal C$ for every $s\in S$. Take any $0\ne x\in\mathbb Z_3$ and an interval of $N\ge1$ exponents. Setting $x=1$ gives the ordinary ternary digits of powers of two.

For $S=\{0,u,v\}$, $0<u<v$, the count is $O_{u,v}(N^{0.37618})$, uniformly in $x$ and the interval. The smaller exponent comes from excluding a signed slope relation. For $S=\{0,2,8\}$ the two bounds give

$$
\min\left\{\left\lceil N/158750993124\right\rceil,
\left\lceil N/2\right\rceil^{0.228391397608}\right\}.
$$

* If $S$ occupies at least $J$ classes modulo $2\cdot3^m$ and $2\le J\le6$, there are at most $2^m\lambda_{J-1}^n$ starts for $N\le2\cdot3^n$. No bound on the sizes of the shifts is needed.
* With at least six distinct classes modulo 54, all starts lie in at most one class modulo 54. For $x=1$ there are at most 121,400 starts in any interval of $2\cdot3^{30}=411{,}782{,}264{,}189{,}298$ exponents. The result applies to each fixed pattern satisfying this condition.

The examples attaining the geometric maxima use general multipliers. The dyadic inequalities give upper bounds. None of these statements implies that a longer pattern occurs. **Finiteness of the individual clean powers remains open.**

## Why the spacing improves

Removing the initial zero trits leaves a unit $y$ for which $y,4y,256y$ are clean. The [prefix certificate](lean/SpacingTable.lean) lists 6,558 extendible 39-trit prefixes. A recurrence bounds their number and Lean verifies the list is exhaustive. In time order their smallest circular gap is $D=158{,}750{,}992{,}638$.

Two actual starts must also pass the digit test **together**. [The six-product test](lean/Boundary.lean) rules out all differences congruent to $D$ modulo $2\cdot3^{41}$. One joint prefix survives 41 trits and none survives 42. Since all differences are divisible by 486, the separation increases to $D+486$. This lower bound need not be optimal.

[`CombinedBound.digits`](lean/CombinedBound.lean) checks the minimum on page 44 with denominator $D$. [`Strict.interval` and `Strict.digits`](lean/Strict.lean) prove the stronger one-per-window statement with length $D+486$. Partition into consecutive blocks of this length and a possible shorter last block to get the displayed ceiling. Page 49 explains this last substitution, which is a written deduction.

## Where Lean checks each claim

| Paper | Result | Selected clients in [Contracts.lean](lean/Contracts.lean) or linked files |
| --- | --- | --- |
| §§1–8, A and B | Bounds using every distinct level, sharp examples, signs | `maximum`, `affine`, `oddFamily`, `units` |
| §§2 and 9, C | Integer visits with explicit $O(1/J)$ excess over $\log_3\sqrt2$, limit, fixed infinite systems | `threeVisits`, `estimate`, `limiting`, `infinite` |
| §§9a–9b, E | Interval estimates, templates and progressions | `triples`, `patterns`, `progression`, `rounded` |
| §§10–14a, F | Necessary signed relation, strict saving for powers, fixed shifts | `signedException`, `pricedTree`, `powerAffine`, `allShifts` |
| §§14b–14c, G and H | First strict drop, uniform count and the doubling orbit | `fourth`, `multipliers`, `dyadic` |
| §§14d–14e, I | Known component, recurrence, congruence and interval bound | `component`, `recurrence`, `orbitExact`, `multiple`, `special` |
| §§14f–14j, J | Affine maxima and exact dimensions for four, five and six | `fourBound`, `exactFourth`, `thirdDistance`, `bounds56`, `exactFifth`, `exactSixth` |
| §14k, K | Longer patterns and sets of dyadic starting points | `multiShifts`, `multiPowers`, `multiDyadic` |
| §§14l–14m, L | Residue product and explicit bounds for separated shifts | `explicitConstant`, `residueProduct`, `separatedPowers`, `refined`, `sixResidues` |
| §§1–2 and 14f–14j | Single extremal statement for $2\le J\le6$ | [`Maximum.sharp`](lean/Maximum.lean) |
| §§S1–S4, M | Exhaustive prefixes and circular gap | [`VIIInterval.separation`](lean/SpacingResult.lean), [`CombinedBound.adic`](lean/CombinedBound.lean) |
| §§S5–S6, N | Excluding equality and strengthening the interval | [`Boundary.cannot`](lean/Boundary.lean), [`Strict.gap`, `Strict.digits`](lean/Strict.lean) |

**Theorem D has a separate written proof.** Sections 15–19b argue for the exact value $\beta_{J-1}$ for all $J\ge181$. Two Python programs check the finite recurrence. The entropy reduction and asymptotic equivalent remain outside Lean. None of the claims in the table depends on D. The exact maxima for $7\le J\le180$ remain undetermined here.

## Prior work

[Abram and Lagarias](https://arxiv.org/abs/1308.3133) already give the two-form upper bound. Their [Theorem 1.7](https://arxiv.org/pdf/1308.3133#page=8) gives the cubic value for the pair $1,13$ and [Theorem 5.2](https://arxiv.org/pdf/1308.3133#page=30) gives the dimension of the component $1,4,256$. [Iuzhakov, §15](https://github.com/ppadfoot/lagarias-zero-dimension/blob/b22af3eed71148ba086b942fd75db447d60cce7a/paper/generalized_exceptional.tex) gives the generalized limiting dimension and contains the related additive capacity argument. The contributions proposed here include upper bounds and matching examples for three through six forms, and quantitative consequences for fixed patterns. The earlier [Result II](../002-local-bounds/README.md) implies a spacing of 9,565,932 for this triple. See §§3, 21 and S1 for context, including Ullberg’s work and the limits of the literature comparison.

## Quick start

From this directory, with Python 3.10 or later, run

```sh
python3 -IB verify.py --quick
```

This checks file hashes, pins and finite calculations. For the full Lean run see the [verification guide](VERIFICATION.md). This directory contains the mathematical sources and checking scripts. The external Lean and Mathlib dependencies are pinned separately. See the [license](LICENSE) for MIT terms for code and CC BY 4.0 terms for the paper and data.
