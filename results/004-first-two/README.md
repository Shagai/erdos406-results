# The first ternary 2 in a family of powers of two

**Research paper · Result IV · 18 December 2026**

[Read the paper](paper/first-two.pdf) · [Check the statements](lean/Contracts.lean) · [Reproduce the verification](VERIFICATION.md) · [Contributions](AI_DISCLOSURE.md)

For $n\ge0$ let $b(n)$ be the first index carrying a $2$ in $2^n$ written in base three, counting the units place as index zero. Set $b(n)=\infty$ if the word omits $2$.

## The sharp bound

Take integers $0\le i\le j\le\ell$ and put

$$
t=3^i+3^j+3^\ell,\qquad n=t-1,\qquad t\notin\{3,9\}.
$$

Then **$b(n)\le j+25$**. For **every $j\ge24$ the maximum is $j+19$**, attained precisely at $(i,\ell)=(j-3,j+6)$. Repetitions are allowed. All cases with $b(n)-j\ge20$ appear below.

| $i$ | $j$ | $\ell$ | $b(n)$ | Offset |
|---:|---:|---:|---:|---:|
| 11 | 14 | 19 | 34 | 20 |
| 13 | 16 | 34 | 36 | 20 |
| 18 | 21 | 27 | 44 | 23 |
| 20 | 23 | 29 | 48 | 25 |

If $q=b(n)$ in this theorem, every nonnegative $m\equiv n\pmod{2\cdot 3^q}$ has **the same first position** $q$. The exponent $68\,728\,007\,328\,110$ in the last row shows why an extra factor of three matters. Adding $2\cdot3^{47}$ preserves the first 48 digits but changes digit 48 from 2 to 0.

## A criterion on the low digits of the exponent

Write $s_3$ for ordinary ternary digit sum. For every nonnegative $n,r$, if $n+1$ is incongruent to each of $0,1,3,9$ modulo $3^r$ and

$$
s_3((n+1)\bmod 3^{r+27})\le3,
$$

then $b(n)\le r+27$. The constant 27 is sharp, including when a smaller constant is substituted on both sides. Use $r=21$ in the last row above. As a consequence, under $s_3(n+1)\le4$, the clean exponents are exactly $0,2,8$.

## Why this is relevant to problem 406

[Yi Yu](https://aixiv.online/abs/2612.02173) gives a conditional $j+64$ triple window, and a digit $2$ at $i+5$ in the one-summand case for $i\ge4$. Our proof uses two elementary shift identities and its own finite reduction. The sharp location and the extremizers are the proposed contribution.

For $n>8$ the bare exclusion of this family already follows from broader signed-weight results of [Per Ullberg](https://github.com/hmzakat-byte/erdos-406-research/blob/7be82e763a766700fe0e9aa1a08b0996bc4027d2/updates/2026-12-17/paper/intervals.tex#L223-L235) and [Michael Audric](https://aixiv.online/abs/2612.05536). Indeed $n$ is a sum of at most four signed powers. Audric's sharp $r+122$ uses a different residue parameter and digit budget. We make no general priority claim. Finiteness for unrestricted $n$ remains open.

## Start here

Run from this directory with Python 3.10 or later. The quick check uses the standard library and needs no network or Lean installation.

```sh
python3 -B verify.py --quick
```

The [case file](certificates/cases.tsv) contains every low word from the paper's reduction. The [summary](certificates/cases.json) also checks the shorter tables embedded directly in the Lean proof. The universal results depend on the Lean proof, including its finite reductions. The Python results are separate safeguards.

The [verification guide](VERIFICATION.md) explains the pinned Lean 4.12.0 build, the audit, and a second kernel replay of the exported statements in Lean 4.36.0. See the [run record](certificates/RUN.md), [axiom inventory](certificates/audit.txt), [printed reports](certificates/printed-axioms.txt), [second check](certificates/secondary.json) and [file hashes](SHA256SUMS).

Research direction and supervision by Jorge Camarero Vera. See [AI disclosure](AI_DISCLOSURE.md) and [license and attribution](LICENSE).
