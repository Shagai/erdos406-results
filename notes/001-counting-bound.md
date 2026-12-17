# Why two blocks of ternary digits improve the count

[Submission I](../results/001-counting-bound/README.md) · [Lean theorem](../results/001-counting-bound/Counting/Final.lean#L14) · [External review](https://erdosproblemaday.com/submission/c6zmvv) · 17 December 2026

The power $2^8=256=(100111)_3$ uses only the digits 0 and 1. Call such numbers **clean**. How many of the first $X$ powers of two, starting at $2^0$, are clean?

Counting possible strings of digits gives the classical exponent $\log_3 2$. The improvement comes from asking **where in a period those strings can occur**. The proof bounds how many can cluster in a short interval of exponents.

A 3-adic integer can have infinitely many digits to the left. Each step below uses only finitely many of them. For integers $a\ge 0$ and $X\ge 2$, let $N_u(a,X)$ count the exponents $a\le n<a+X$ for which $u2^n$ is clean. For every nonzero 3-adic integer $u$, the [pinned Lean proof](https://github.com/Shagai/erdos406-counting-lean/tree/002e55ba1ffc930156fbd255822c31efb8912d02) gives

$$
N_u(a,X)\le 200X^\beta\le 200X^{0.577165},
\qquad 0.57716455<\beta<0.57716456.
$$

The [ordinary count](../results/001-counting-bound/Counting/Corollaries.lean#L31) is $N_1(0,X)$. The proportion $N_1(0,X)/X$ tends to zero. The bound still grows with $X$, so [Erdős's finiteness question](https://www.erdosproblems.com/406) remains open.

## What was already known

- **Jeffrey C. Lagarias** extended Narkiewicz's ordinary-power estimate to every nonzero 3-adic multiplier. [Theorem 1.4, equation (1.9)](https://arxiv.org/pdf/math/0512006v4#page=4) gives $2X^\alpha$ with $\alpha=\log_3 2\approx 0.630930$. His [proof](https://arxiv.org/pdf/math/0512006v4#page=20) counts $1\le n\le X$. Taking the multiplier $u2^a/2$ gives exactly our window, since 2 is invertible in the 3-adic integers.
- **Mario Heinrich Thaler** published a [Lean-checked uniform bound](https://doi.org/10.5281/zenodo.24130045) on 11 November 2026. [Theorem 4(b), p. 3](https://zenodo.org/records/24130045/files/Erdos_ternary_power_saving.pdf?download=1#page=3) gives $\tfrac{9}{2} X^\theta\log X$, where $\theta=\log(9/5)/\log(27/10)\approx 0.591780$. It counts $0\le n<X$, so use the multiplier $u2^a$. The [note](https://aixiv.online/abs/2611.01216) credits Claude Fable 5 with the mathematics, text and formalization under Thaler's direction.

Thus uniformity in the multiplier already gives uniformity in the starting point. **Submission I improves the exponent to 0.577165 and removes the logarithmic factor.** In their [17 December 2026 review](https://erdosproblemaday.com/day/406-powers-of-two-ternary-counting-bound-lean-rebuilt), Patrick White and Claude reported that this was the smallest exponent they had found with a complete machine-checked proof.

The Fourier approach has precedents in Thaler's note and [Han Yu's power saving for ordinary powers](https://arxiv.org/abs/2611.35742v1). [Per Ullberg's December manuscript](https://aixiv.online/abs/2612.01664) proposes the smaller exponent $0.547722972$ for ordinary powers missing any ternary digit and reports Lean proofs of selected lemmas.

## When does the smaller exponent help?

The constant 200 matters. The rounded bound first beats the interval length at $X=276{,}637$. It beats **Thaler's closed form** beyond about $4.19\times10^{12}$, but at that point Lagarias's estimate is smaller than both. It beats **Lagarias's bound** only beyond about $1.58\times10^{37}$.

Each entry below is the approximate real value of $X$ where the competing expression equals $200X^b$. Above that value, $200X^b$ is smaller. The comparisons use natural logarithms and the exact exponents in the formulas above.

| Competing expression | $b=\beta$ | $b=0.577165$ |
| --- | ---: | ---: |
| Interval length $X$ | $276{,}633.1$ | $276{,}636.8$ |
| Thaler, $\tfrac{9}{2} X^\theta\log X$ | $4.1871\times10^{12}$ | $4.1882\times10^{12}$ |
| Lagarias, $2X^\alpha$ | $1.5805\times10^{37}$ | $1.5816\times10^{37}$ |

These are numerical comparisons of upper bounds. Thaler's Theorem 4(a) also allows a choice of digit depth. The table compares only the closed form in 4(b).

<details>
<summary>How to reproduce the crossover points</summary>

For the length and Lagarias rows, solve directly for $200^{1/(1-b)}$ and $100^{1/(\alpha-b)}$, respectively. For Thaler set $y=\log X$. The equation $y\exp((\theta-b)y)=400/9$ has one positive solution because its left side increases strictly. This Python calculation uses the rational inputs from [Exponent.lean](../results/001-counting-bound/Counting/Exponent.lean). The approximations in the table are separate from Lean's proof.

```python
from math import exp, log

L, S = 318810 / 400000, 648316 / 1000000
delta = log(L / S) / log(3)
gamma = L ** (1 / (1 - delta))
beta = log(4 * gamma) / log(9 * gamma)
alpha = log(2) / log(3)
theta = log(9 / 5) / log(27 / 10)

for b in (beta, 0.577165):
    lo, hi = 0.0, 400 / 9
    for _ in range(60):
        y = (lo + hi) / 2
        if y * exp((theta - b) * y) < 400 / 9:
            lo = y
        else:
            hi = y
    print(b, 200 ** (1 / (1 - b)), exp(y), 100 ** (1 / (alpha - b)))
```

</details>

## Proof sketch

### 1. Turn a multiplier into a shift

Absorb the starting point into $u$ by multiplying it by $2^a$. Divide out all factors of 3, which only contribute zeros at the low end. A clean product must now end in 1. Since $2\equiv-1\pmod 3$, only one parity of exponent can work. Write the shifted exponent as $2j+\varepsilon$ with $\varepsilon$ fixed.

Choose a positive block length $h$ and put $q=3^h$. Modulo $3q^2$, [powers of 4](../results/001-counting-bound/Counting/Prefix.lean#L106) run through every residue congruent to 1 modulo 3 exactly once in a period of $q^2$. The remaining multiplier, including $2^\varepsilon$, is therefore some $4^e$ at this precision. We need only consider $4^t$ with $t=e+j$ in an interval of length at most $X$.

### 2. Read the next two blocks together

Starting just to the left of the units digit 1, read two blocks of $h$ digits each from right to left. Write their values as $d$ and $z$. Every qualifying exponent must satisfy

$$
4^t\equiv 1+3d+3qz\pmod{3q^2}.
$$

Each block has $2^h$ choices. If $X\le q^2$, two different qualifying exponents cannot give the same pair, by the period and the fixed parity. Counting all $4^h$ pairs at a scale $q^2$ comparable to $X$ would just give $\log_9 4=\log_3 2$ again.

The low block $d$ fixes $p=t\bmod q$ because 4 has order $q$ modulo $3q$. Write $t=p+qm$. Advancing $m$ by one multiplies the power by $4^q=1+3qc$, where $c\equiv1\pmod 3$. It moves the upper block $z$ by the fixed step $(1+3d)c$ modulo $q$. This step is invertible, so each choice of $z$ gives exactly one position $m$ modulo $q$.

For example, take $h=2$, so $q=9$. Each block can be $00,01,10,11$ in base three, with values $0,1,3,4$. Since $4^9\equiv 1+27\cdot7\pmod{243}$, the two low blocks below give different lists of allowed positions.

| Low block $d$ | Exponent $t$ | Upper block $z\bmod 9$ | Allowed $m\bmod 9$ |
| --- | --- | --- | --- |
| $00$ | $9m$ | $7m$ | $0,3,4,7$ |
| $01$ | $1+9m$ | $m$ | $0,1,3,4$ |

Position $m=1$ works in the second row and fails in the first. A short interval restricts $m=\lfloor t/q\rfloor$ to a run of positions, possibly wrapping around zero. We need a bound on how many pairs land in that run **across all low blocks**. The [block calculation](../results/001-counting-bound/Counting/Prefix.lean#L200) and [injection](../results/001-counting-bound/Counting/Prefix.lean#L435) justify counting these candidates even though higher digits may disqualify some.

### 3. Control clustering with two averages

Fourier sums measure clustering by assigning each position $m$ an angle $2\pi k m/q$ at frequency $k$. Nearby angles reinforce one another. Spread-out angles can cancel. For fixed $d$, we sum over every possible upper block, so each upper digit contributes a separate choice between two angles. The magnitude of the average of two unit vectors is the absolute cosine of half their angle difference. This turns the [upper-block average](../results/001-counting-bound/Counting/Fourier.lean#L87) into a product of cosines.

Reveal one ternary digit at a time. Each residue has three possible extensions, or *lifts*, to the next power of 3. Lean bounds how fast the cosine products shrink on average by attaching a positive weight to each residue.

- **$L=0.797025$** works for any two distinct branches. Flip a digit of $d$ at position $i$, counting from zero with $i+2\le h$. The two inverse steps agree modulo $3^{i+1}$ and differ modulo $3^{i+2}$. That gives [two distinct lifts](../results/001-counting-bound/Counting/SlopeRows.lean#L31), even after multiplying by a frequency coprime to 3. The pair can change from one residue to the next.
- **$S=0.648316$** works when all three branches are averaged. This occurs when summing over a [complete row of frequency residues](../results/001-counting-bound/Counting/TransferRows.lean#L99).

For each set of branches the [average weighted product](../results/001-counting-bound/Counting/Transfer.lean#L128) at the next level is at most $L$ or $S$ times the parent's weighted product. The two estimates use different polynomial weights, each varying by a factor at most $5/4$. Removing a weight costs that factor just once over a whole run of levels.

Lean uses the rational upper bounds above. The [reviewers' numerical estimates](https://github.com/pw/erdosproblemaday-verification/blob/ede72f3bc8c1e88c8655b8831fca20284062df7d/406/camarero-counting-lean-rebuilt/logs/spectral.log) of about $0.79702316$ for the worst fixed pair and $0.64831475$ for all three serve as a separate check.

### 4. Balance the length of the interval against clustering

For $q\le X\le q^2$, the permitted run fits in an arc covering a fraction $\Delta\le 3X/q^2$ of the circle. The two averages give an upper bound on the fraction of pairs in the arc. Up to a fixed constant it is

$$
\underbrace{\Delta}_{\text{arc length}}+
\underbrace{L^h\Delta^\delta}_{\text{possible clustering}}.
$$

Here $\delta$ measures the difference between the two rates. Choose $\gamma$ to balance the two terms.

$$
\delta=\frac{\log(L/S)}{\log 3},\qquad
\gamma=L^{1/(1-\delta)}\approx0.756248.
$$

When $X$ is close to $(9\gamma)^h$, the length term is of order $\gamma^h$. The clustering term is of the same order because $L^h(\gamma^h)^\delta=\gamma^h$. This cuts the count from all $4^h$ pairs to at most a constant times $(4\gamma)^h$ even though we use a period of length $9^h$, larger than $X$.

<details>
<summary>From the cosine products to the explicit constant</summary>

Put $s_d=((1+3d)c)^{-1}\bmod q$ and $b_d=\lfloor 4^p/(3q)\rfloor$. Expanding $(1+3qc)^m$ modulo $3q^2$ gives $m\equiv s_d(z-b_d)\pmod q$. Let $F(k)$ be the sum of $\exp(2\pi i k m/q)$ over all pairs $(d,z)$, divided by $4^h$. At fixed $d$ the offset only rotates the sum. Averaging over $z$ gives magnitude

$$
R_h(k s_d)=\prod_{j=1}^{h}\left|\cos\left(\frac{\pi k s_d}{3^j}\right)\right|.
$$

Divide a residue by its modulus and let $x$ be the distance of this ratio from the nearest integer. The three lifts have distances $x/3,(1+x)/3,(1-x)/3$, in some order. With the appropriate weight $w$, the average of $\cos(\pi y)w(y)$ over any pair of these branches is at most $Lw(x)$. With a different weight, the average over all three is at most $Sw(x)$. Lean checks these inequalities on $0\le x\le1/2$ using [upper bounds for cosine](../results/001-counting-bound/Counting/Transfer.lean#L66) and polynomial inequalities.

For $K=3^r\le q$, group $1\le k<K$ by the number of factors of 3 in $k$. Each factor removes one level since $R_{j+1}(3v)=R_j(v)$. Write $k=3^{r-\ell}v$ with $1\le\ell\le r$, $1\le v<3^\ell$ and $3\nmid v$.

In each group the product now has $h-r+\ell$ factors. [Pair the low words](../results/001-counting-bound/Counting/SlopeRows.lean#L95) over the last $h-r$ levels to gain the factor $L^{h-r}$. On the remaining $\ell$ levels, extend the nonnegative sum over $v$ to all residues. Multiplication by $s_d$ permutes them. The [group bound](../results/001-counting-bound/Counting/SlopeRows.lean#L142) is $(5/4)^2 L^{h-r}(3S)^\ell$. Since $L^{h-r}(3S)^r=L^hK^{1-\delta}$, [summing the geometric series](../results/001-counting-bound/Counting/Conductor.lean#L50) gives the [spectrum estimate](../results/001-counting-bound/Counting/Spectrum.lean#L11)

$$
\sum_{k=1}^{K-1}|F(k)|\le 4 L^h K^{1-\delta}.
$$

Cover the permitted run by an [arc](../results/001-counting-bound/Counting/BlockArc.lean#L29) of length $\Delta=\min(q,\lceil X/q\rceil+1)/q$. Take the largest power of three $K\le 1/\Delta$. Center a [Fejér kernel](../results/001-counting-bound/Counting/Fejer.lean#L136) on the arc. The squared magnitude of the sum of waves of frequencies $0,\ldots,K-1$ is at least $(2K/\pi)^2$ throughout the arc and nonnegative elsewhere. Expanding the square and applying the spectrum estimate [bounds the fraction of pairs](../results/001-counting-bound/Counting/Assembly.lean#L29) by

$$
\frac{\pi^2}{4}\left(\frac1K+8L^h K^{-\delta}\right).
$$

For $X\le(9\gamma)^h$ we have $1/K<3\Delta\le9\gamma^h$. Since $9^\delta<2$ and $\pi^2<10$, this gives at most $(125/2)\gamma^h$.

</details>

Increasing $h$ by one multiplies the interval scale by $9\gamma\approx6.806$ and the counting bound by only $4\gamma\approx3.025$. The exponent is the ratio of their logarithms.

For $X\ge9$, [choose](../results/001-counting-bound/Counting/Scale.lean) $h=\lceil\log_{9\gamma}X\rceil$. Then $q\le X\le(9\gamma)^h<q^2$. The [final estimate](../results/001-counting-bound/Counting/Scale.lean#L148) is

$$
N_u(a,X)\le \frac{125}{2}(4\gamma)^h\le 200X^\beta,
\qquad \beta=\frac{\log(4\gamma)}{\log(9\gamma)}\approx0.5771645520.
$$

Rounding $h$ up costs a factor at most $4\gamma<16/5$. For $2\le X<9$, the interval length suffices. Lean [bounds $\beta$ between two rationals](../results/001-counting-bound/Counting/Exponent.lean#L122) before [rounding upward](../results/001-counting-bound/Counting/Corollaries.lean#L8).

---

OpenAI Codex prepared this note under the direction and supervision of Jorge Camarero Vera. The [original proof and reproduction instructions](../results/001-counting-bound/README.md) are unchanged.
