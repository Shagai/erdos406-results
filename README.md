# Erdős 406 · Research results

Which powers of two use only 0 and 1 in base three? The exponents 0, 2 and 8 work. [Erdős Problem 406](https://www.erdosproblems.com/406) asks whether only finitely many do. Both results here allow infinitely many isolated exceptions.

| Result | What it proves | Evidence |
|---|---|---|
| [I · Uniform counting bound](notes/001-counting-bound.md) | In any interval of length $X\ge 2$, at most $200X^{0.577165}$ exponents qualify. The bound also holds for every nonzero 3-adic multiplier. | [Proof sketch](notes/001-counting-bound.md#proof-sketch), [Lean 4.12.0 release](results/001-counting-bound/README.md) and [axiom audit](results/001-counting-bound/Audit.lean) |
| [II · Sharp local bounds](results/002-local-bounds/paper.pdf) | In 9,565,940 consecutive exponents at most four powers pass the lowest 63 ternary digits. Five can pass at 62. In 250,002 exponents the sharp width for at most three is 85. | [Lean proofs and audit](results/002-local-bounds/lean/README.md), [reproduction guide](results/002-local-bounds/VERIFICATION.md) and [additional searches](results/002-local-bounds/supplement/README.md) |

## What the counting bound improves

[Lagarias's Theorem 1.4](https://arxiv.org/pdf/math/0512006v4#page=4) already gives uniformity in the 3-adic multiplier. [Thaler's Lean-checked Theorem 4(b)](https://doi.org/10.5281/zenodo.24130045) gives a uniform exponent of about $0.5918$ with a logarithmic factor. Result I lowers the exponent to **0.577165 with no logarithmic factor**. The [17 December 2026 review](https://erdosproblemaday.com/submission/c6zmvv) reports this as the smallest exponent the reviewers found with a complete machine-checked proof.

The factor 200 matters. The rounded bound becomes smaller than Thaler's closed form at about $4.19\times10^{12}$ and smaller than Lagarias's $2X^{\log_3 2}$ at about $1.58\times10^{37}$. The [companion note](notes/001-counting-bound.md) shows how to reproduce both comparisons and why two blocks of ternary digits give the saving.

## Provenance and credit

Result I is an exact file snapshot of [v0.1.0](https://github.com/Shagai/erdos406-counting-lean/tree/002e55ba1ffc930156fbd255822c31efb8912d02). Cite that release for the original formalization. Its SHA-1 history and [verification run](https://github.com/Shagai/erdos406-counting-lean/actions/runs/47564805258/job/145814030071) remain upstream. This collection uses a separate SHA-256 history. The snapshot includes the original attribution and workflow for provenance.

Result II is a computer-assisted partial result in review. The [Lean supplement](results/002-local-bounds/lean/README.md) proves all four rows of Theorem 1 and the ordinary-power corollary in the kernel. The [explicit statements](results/002-local-bounds/lean/kernel/VerifiedWide.lean) use the digits of the actual powers. The [full axiom audit](results/002-local-bounds/lean/evidence/full-audit.txt) includes the exhaustive searches. Read the [contribution statement](results/002-local-bounds/AI_DISCLOSURE.md) and [source manuscript](results/002-local-bounds/paper.tex).

Jorge Camarero Vera directed and supervised the research. AI agents developed arguments, code and checks. OpenAI Codex prepared the Lean formalization and the local-bounds manuscript. The attribution in the historical snapshot does not establish personal checking of each proof or program.

## Verification

Check the collection with `shasum -a 256 -c SHA256SUMS` at the root. Run each result from its own directory. The nested workflow files preserve their standalone context. The collection workflow is manual and replays the numerical bounds. The two Lean projects use separate pinned toolchains. For the generated proof and exhaustive Lean checks, follow the [Result II instructions](results/002-local-bounds/lean/README.md).

```sh
(cd results/001-counting-bound && lake exe cache get && lake build && python3 audit_axioms.py)
(cd results/002-local-bounds && python3 verify.py --jobs 4)
(cd results/002-local-bounds/lean && lake build && python3 -B audit.py)
```

Only use the Mathlib cache on a supported platform. For the original release follow its Linux instructions.
## Licenses

Result I retains its [original terms](LICENSE). The new code is available under MIT. The new paper, figures, data and research documentation are available under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). See the [license and attribution details](results/002-local-bounds/LICENSE).
