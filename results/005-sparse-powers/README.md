# How many powers of two have few nonzero ternary digits?

**Research paper · Result V · 18 December 2026**

[Read the paper](paper/sparse-powers.pdf) · [Inspect the statements](lean/Contracts.lean) · [Reproduce the checks](VERIFICATION.md) · [Contributions](AI_DISCLOSURE.md)

Let $w(n)$ be the number of **nonzero positions** in the ordinary ternary expansion of $2^n$. A $2$ counts once. Write $E_K=\{n\in\mathbb N:w(n)\le K\}$, including $n=0$. We count exponents on the entire half-line, without an upper cutoff.

$$
\sum_{n\ge0}\frac1{w(n)^{10}}\le41\,000,\qquad
|E_K|\le41\,000 K^{10},\qquad |E_K|=o(K^{10}).
$$

The set $E_K$ is finite for every integer $K\ge0$. It can be covered by at most $100K^{10}$ intervals $[x,x+410)$ with $x\in E_K$. On finite samples with gaps of at least 410, the inverse tenth moment is at most 100.

## A direct application to problem 406

Call a power clean if it has only the ternary digits 0 and 1. Write $R(n)$ for the number of maximal runs of ones in a clean $2^n$. A long run has just two endpoints. For example, $2^8=(100111)_3$ has four ones and two runs. Multiplying by two replaces the runs by $(3^3-1)+(3^6-3^5)$.

Over the clean exponents the sum of $R(n)^{-10}$ is at most $41\,984\,000$. The number with at most $K$ runs is finite, at most $41\,000(2K)^{10}$ and $o(K^{10})$. The run lengths and the gaps between them are unrestricted. See [the run proof](lean/Ternary/Runs.lean) and page 12 of the paper.

Neither the weight nor the number of runs has been bounded uniformly on clean powers. **Finiteness of the full set in problem 406 remains open.**

## Two more general forms

**Signed representations.** Fix $u\in\mathbb R\setminus\{0\}$ and a positive integer $W$. For $n\in\mathbb Z$ minimize $k\ge1$ over

$$
B u2^n=\sum_{i=1}^k c_i3^{e_i},\qquad
1\le B\le3^W,\quad |c_i|\le3^W,\quad e_i\ge0 .
$$

All data on the right and $B$ are integers. They may vary with $n$. Positions can repeat and coefficients may be negative or zero. Write $k_n$ for the minimum when a representation exists, and omit the exponent otherwise.

* The sum of $k_n^{-10}$ is at most $41\,000W$.
* The set with $k_n\le K$ is finite, has cardinality at most $41\,000WK^{10}$ and has cardinality $o(K^{10})$ for fixed $u,W$.
* At most $100K^{10}$ anchored intervals of length $410W$ suffice, or $41\,000K^{10}$ intervals of length $W$ after subdivision. All intervals are half open. The smaller intervals need no anchor condition.

**Shifts.** Compare the ordinary digit word with its shift by $p\ge1$, extending both ends by zero. Count unequal positions as $\Delta_p(n)$. For each fixed $p$, the inverse tenth moment of $\Delta_p$ is bounded by $41\,000$ independently of $p$. If $p$ can vary in $[1,W]$, the entire set admitting some $\Delta_p(n)\le K$ is covered by at most $100K^{10}$ intervals of length $410W$, anchored in that set. For clean words $\Delta_1=2R$. See [the identity](lean/Ternary/Changes.lean) and [its application](lean/Ternary/Shifted.lean).

## Interpretation and earlier work

For fixed $K$, finiteness in the ordinary case follows already from Schlickewei's result recorded by [Pethő and Tichy, Theorem 0](https://publi.math.unideb.hu/paper/70/download/10_5486_PMD_1993_1317.pdf). The binary digit sum is one and the ternary digit sum is at most $2K$. [Albayrak and Bell, Theorems 1.1 and 4.1](https://arxiv.org/abs/2304.09223) give effective bounds for sparse automatic intersections. Their result also covers finiteness with a fixed bound on the number of runs.

The proposed contribution is the explicit polynomial dependence on the budget, a simultaneous summability estimate, and the signed and covering versions. No optimality or global priority claim is made. The analytic input is [Matveev's Theorem 2.2](https://www.mathnet.ru/eng/im314), as [formalized by Javier Cobos del Álamo and contributors](https://github.com/jcobosmeta/lean-matveev-theorem/blob/4ecdc9f1dc6bac40a7f61ca41f620b176704e550/Matveev/Thm22.lean). Its weighted coefficient condition matters for the estimate.

## Start here

Run from this directory with Python 3.10 or later for the file and arithmetic checks. These need no network or Lean installation.

```sh
python3 -B verify.py --quick
```

The [verification guide](VERIFICATION.md) describes the pinned Lean 4.36.0 build, axiom audit, fresh kernel replay and optional Rust check. The [run record](certificates/RUN.md), [root inventory](certificates/audit.txt), [printed axioms](certificates/printed-axioms.txt) and [second check](certificates/secondary.json) distinguish those layers. The [exact charges](certificates/charges.tsv), [ordinary examples](certificates/ordinary.tsv) and [numerical controls](certificates/numbers.json) are separate from the proof of the infinite series. The [file manifest](SHA256SUMS) covers the package.

Research direction and supervision by Jorge Camarero Vera. See [AI disclosure](AI_DISCLOSURE.md) and [license and attribution](LICENSE).
