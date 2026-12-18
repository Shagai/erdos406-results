# Erdős 406 · Research results

Which powers of two use only 0 and 1 in base three? The exponents 0, 2 and 8 work. [Erdős Problem 406](https://www.erdosproblems.com/406) asks whether only finitely many do. The results below leave finiteness open.

| Result | What it proves | Evidence |
|---|---|---|
| [I · Uniform counting bound](notes/001-counting-bound.md) | In any interval of length $X\ge 2$, at most $200X^{0.577165}$ exponents qualify. The bound also holds for every nonzero 3-adic multiplier. | [Proof sketch](notes/001-counting-bound.md#proof-sketch), [Lean 4.12.0 release](results/001-counting-bound/README.md) and [axiom audit](results/001-counting-bound/Audit.lean) |
| [II · Sharp local bounds](results/002-local-bounds/paper.pdf) | In 9,565,940 consecutive exponents at most four powers pass the lowest 63 ternary digits. Five can pass at 62. In 250,002 exponents the sharp width for at most three is 85. | [Lean proofs and audit](results/002-local-bounds/lean/README.md), [reproduction guide](results/002-local-bounds/VERIFICATION.md) and [additional searches](results/002-local-bounds/supplement/README.md) |
| [III · At least 56 ones](results/003-56-ones/README.md) | If $n>8$ and the lowest 19 ternary digits of $2^n$ omit 2, its full ternary digit sum is at least 56. Any further solution therefore contains at least 56 ones. | [Paper](results/003-56-ones/paper/56-ones.pdf), [Lean theorems](results/003-56-ones/lean/Ones/Main.lean), [verification record](results/003-56-ones/certificates/RUN.md) and [axiom audit](results/003-56-ones/certificates/axioms.txt) |
| [IV · The first ternary 2](results/004-first-two/README.md) | For $n=3^i+3^j+3^\ell-1$ with $0\le i\le j\le\ell$ and $n\notin\{2,8\}$, the first 2 in $2^n$ is at index at most $j+25$, counting from zero. For every $j\ge24$ the maximum is $j+19$. | [Paper](results/004-first-two/paper/first-two.pdf), [Lean statements](results/004-first-two/lean/Contracts.lean), [verification](results/004-first-two/VERIFICATION.md) and [audit](results/004-first-two/certificates/RUN.md) |
| [V · Powers with few nonzero ternary digits](results/005-sparse-powers/README.md) | If $w(n)$ counts the nonzero trits of $2^n$, then $\sum_{n\ge0}w(n)^{-10}\le41\,000$. At most $41\,000(2K)^{10}$ clean powers have at most $K$ runs of ones. | [Paper](results/005-sparse-powers/paper/sparse-powers.pdf), [Lean statements](results/005-sparse-powers/lean/Contracts.lean), [verification](results/005-sparse-powers/VERIFICATION.md) and [audit](results/005-sparse-powers/certificates/RUN.md) |
| [VI · Binomial descent](results/006-binomial-descent/README.md) | If $n>8$ is the least further exponent for which $2^n$ omits the ternary digit 2, then $3\mid\binom{2^n}{m\,2^{n-14}}$ for all $1\le m<16384$. | [Paper](results/006-binomial-descent/paper/binomial-descent.pdf), [Lean statements](results/006-binomial-descent/lean/Contracts.lean), [verification](results/006-binomial-descent/VERIFICATION.md) and [audit](results/006-binomial-descent/certificates/RUN.md) |
| [VII · Sharp Cantor intersections](results/007-cantor-intersections/README.md) | Distinct starts of the clean pattern $0,2,8$ are at least 158,750,993,124 apart. The maximum Hausdorff dimension is determined for two through six affine tests with distinct slopes congruent to 1 modulo 3. | [Reading guide](results/007-cantor-intersections/paper/reading-guide.pdf), [paper](results/007-cantor-intersections/paper/cantor-intersections.pdf), [spacing](results/007-cantor-intersections/lean/Strict.lean), [maximum](results/007-cantor-intersections/lean/Maximum.lean) and [audit](results/007-cantor-intersections/certificates/RUN.md) |

## What the counting bound improves

[Lagarias's Theorem 1.4](https://arxiv.org/pdf/math/0512006v4#page=4) already gives uniformity in the 3-adic multiplier. [Thaler's Lean-checked Theorem 4(b)](https://doi.org/10.5281/zenodo.24130045) gives a uniform exponent of about $0.5918$ with a logarithmic factor. Result I lowers the exponent to **0.577165 with no logarithmic factor**. The [17 December 2026 review](https://erdosproblemaday.com/submission/c6zmvv) reports this as the smallest exponent the reviewers found with a complete machine-checked proof.

The factor 200 matters. The rounded bound becomes smaller than Thaler's closed form at about $4.19\times10^{12}$ and smaller than Lagarias's $2X^{\log_3 2}$ at about $1.58\times10^{37}$. The [companion note](notes/001-counting-bound.md) shows how to reproduce both comparisons and why two blocks of ternary digits give the saving.

## Provenance and credit

Result I is an exact file snapshot of [v0.1.0](https://github.com/Shagai/erdos406-counting-lean/tree/002e55ba1ffc930156fbd255822c31efb8912d02). Cite that release for the original formalization. Its SHA-1 history and [verification run](https://github.com/Shagai/erdos406-counting-lean/actions/runs/47564805258/job/145814030071) remain upstream. This collection uses a separate SHA-256 history. The snapshot includes the original attribution and workflow for provenance.

Result II is a computer-assisted partial result in review. The [Lean supplement](results/002-local-bounds/lean/README.md) proves all four rows of Theorem 1 and the ordinary-power corollary in the kernel. The [explicit statements](results/002-local-bounds/lean/kernel/VerifiedWide.lean) use the digits of the actual powers. The [full axiom audit](results/002-local-bounds/lean/evidence/full-audit.txt) includes the exhaustive searches. Read the [contribution statement](results/002-local-bounds/AI_DISCLOSURE.md) and [source manuscript](results/002-local-bounds/paper.tex).

Result III proves that the only powers of two expressible as sums of at most 55 distinct nonnegative powers of three are 1, 4 and 256. The [paper](results/003-56-ones/paper/56-ones.pdf) compares this with the cutoff of 25 in [Dimitrov and Howe, Theorem 1.2](https://arxiv.org/pdf/2105.06440#page=3). Lean checks the entire residue-class argument, including the exhaustive computation. The [Mathlib statement](results/003-56-ones/lean/Bridge.lean) uses `Nat.digits`. See the [contribution statement](results/003-56-ones/AI_DISCLOSURE.md).

Result IV locates the first digit 2. Only $(i,j,\ell)=(20,23,29)$ attains the offset 25. The [paper](results/004-first-two/paper/first-two.pdf) explains the two shifts, the finite reduction and the distinction from earlier exclusion results. See the [contribution statement](results/004-first-two/AI_DISCLOSURE.md).

Result V counts exponents over the entire half-line. A trit 2 counts once. The number of exponents with $w(n)\le K$ is at most $41\,000 K^{10}$ and is $o(K^{10})$. The [paper](results/005-sparse-powers/paper/sparse-powers.pdf) gives the signed and shift forms and the application to runs of ones in powers omitting 2. See the [contribution statement](results/005-sparse-powers/AI_DISCLOSURE.md).

Result VI restricts how the distinct powers of three in a possible first new example can be split. A surviving interior coefficient with binary valuation at most 14 forces a smaller clean power at exponent $n-2$ or $n-8$ when $n\ge8$ and $2^n$ is clean. The [proof](results/006-binomial-descent/lean/Contracts.lean) uses all [8,192 certificates](results/006-binomial-descent/lean/BinomialDescent/Table.lean) and induction on the number of digits. Finiteness stays open. See the [contribution statement](results/006-binomial-descent/AI_DISCLOSURE.md).

Result VII counts simultaneous visits to the 3-adic Cantor set. Its [proof for ordinary digits](results/007-cantor-intersections/lean/Strict.lean) applies to any interval of nonnegative exponents. It leaves open whether the known triple recurs. The [geometric theorem](results/007-cantor-intersections/lean/Maximum.lean) gives matching upper bounds and examples with general multipliers. Theorem D for $J\ge181$ has a written proof and separate finite checks. See the [contribution statement](results/007-cantor-intersections/AI_DISCLOSURE.md).

Jorge Camarero Vera directed and supervised the research. AI agents developed arguments, code and checks. OpenAI Codex prepared the Lean formalizations and the manuscripts for Results II through VII. No personal verification by the director is claimed.

## Verification

Check the collection with `shasum -a 256 -c SHA256SUMS` at the root. The manual workflow checks the collection hashes and replays the numerical bounds for Result II. Result I uses Lean 4.12.0. Results II and III use Lean 4.28.0. Follow the [Result II instructions](results/002-local-bounds/lean/README.md) and [Result III instructions](results/003-56-ones/VERIFICATION.md) for the exhaustive Lean builds. Result IV uses Lean 4.12.0. Its [verification guide](results/004-first-two/VERIFICATION.md) includes an optional replay in Lean 4.36.0. Result V uses Lean 4.36.0 and the pinned [Matveev formalization](https://github.com/jcobosmeta/lean-matveev-theorem/tree/4ecdc9f1dc6bac40a7f61ca41f620b176704e550). Its [verification guide](results/005-sparse-powers/VERIFICATION.md) includes an optional Rust check with Nanoda. Result VI uses Lean 4.12.0. Its [verification guide](results/006-binomial-descent/VERIFICATION.md) includes a clean build, kernel replay and a direct subset search through 27 ternary positions. Result VII also uses Lean 4.12.0. Its [verification guide](results/007-cantor-intersections/VERIFICATION.md) covers the proof replay, the axiom audit and the prefix calculations. The commands for Results III through VII check recorded evidence and arithmetic without rebuilding the Lean proofs.

```sh
(cd results/001-counting-bound && lake exe cache get && lake build && python3 audit_axioms.py)
(cd results/002-local-bounds && python3 verify.py --jobs 4)
(cd results/002-local-bounds/lean && lake build && python3 -B audit.py)
(cd results/003-56-ones && python3 -IB verify.py quick && python3 -IB checks/evidence.py && python3 -IB checks/manuscript.py)
(cd results/004-first-two && python3 -IB verify.py --quick)
(cd results/005-sparse-powers && python3 -IB verify.py --quick)
(cd results/006-binomial-descent && python3 -IB verify.py --quick)
(cd results/007-cantor-intersections && python3 -IB verify.py --quick)
```

Only use the Mathlib cache on a supported platform. For the original release follow its Linux instructions.

## Licenses

Result I retains its [original terms](LICENSE). The new code is available under MIT. The new papers, figures, data and research documentation are available under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). See the license and attribution details for [Result II](results/002-local-bounds/LICENSE), [Result III](results/003-56-ones/LICENSE), [Result IV](results/004-first-two/LICENSE), [Result V](results/005-sparse-powers/LICENSE), [Result VI](results/006-binomial-descent/LICENSE), and [Result VII](results/007-cantor-intersections/LICENSE).
