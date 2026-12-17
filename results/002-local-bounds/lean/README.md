# Lean verification of the local bounds

[Paper](../paper.pdf) · [Search proofs](kernel/README.md) · [Axiom audit](Audit.lean) · [Compiled replay](evidence/compiled-coverage.txt)

**All four rows of Theorem 1 and its corollary have kernel proofs.** The [final theorems](kernel/VerifiedWide.lean) have no search hypotheses. Start with [`theorem_one_explicit`](kernel/VerifiedWide.lean#L76) and [`ordinary_corollary_explicit`](kernel/VerifiedWide.lean#L107) to see the interval, digits and quantifiers written with natural numbers, functions and lists. The [full audit](evidence/full-audit.txt#L257-L336) covers 9,619 modules and 5,952,424 declarations, including generated proof steps. The final lines give the statements and their transitive axioms.

| Window lengths | Digits tested | Sharp maximum | Kernel coverage |
|---|---|---|---|
| 50,001 and 50,002 | 63 | 3 | [First proof](kernel/VerifiedSmall.lean) and [joint proof](kernel/VerifiedShort.lean) |
| 250,001 and 250,002 | 85 | 3 | [Joint proof](kernel/VerifiedShort.lean) |
| 9,565,939 and 9,565,940 | 57–62 | 5 | [Complete](kernel/VerifiedWide.lean) |
| 9,565,939 and 9,565,940 | 63–101 | 4 | [Complete](kernel/VerifiedWide.lean) |

The table concerns a finite number of digits. For the **entire** ordinary ternary expansion the maximum is three in a window of 250,002 exponents. In a window of 9,565,940 the [paper](../paper.tex) places it between three and four. Lean proves both statements. Finiteness in Erdős problem 406 remains open.

## What the statements mean

- [Windows.lean](LocalBounds/Windows.lean) counts actual exponents in $[a,a+W)$. The theorem `mem_hits_digits` tests digit $j$ of $u2^n$ for every $j<L$. Half-offsets include $B$, so both $W=2B+1$ and $W=2B+2$ are covered.
- [Multipliers.lean](LocalBounds/Multipliers.lean) represents 3-adic integers by coherent least residues. The lemmas `order_exists`, `order_unique` and `mem_passing` justify stripping exactly the initial zeroes. [Consequences.lean](Manuscript/Consequences.lean) covers all-digit upper bounds and ordinary realizations of the nine terminal configurations.
- [Results.lean](LocalBounds/Results.lean) defines `Sharp W L c`. It gives an upper bound for every start and every normalized nonzero 3-adic multiplier, with equality for ordinary powers arbitrarily far out. Its generic `theorem_one` has two explicit computation hypotheses, `ShortOK` and `LongOK`. The [kernel proof](kernel/README.md) establishes the required mathematical coverage directly. The final theorems use neither Boolean premise.
- [Witnesses.lean](LocalBounds/Witnesses.lean) proves the five ordinary examples. The theorems `minimal_small`, `minimal_short` and `minimal_long` rule out every smaller width for the three caps of 3, 3 and 4 respectively. No minimality is claimed for the cap of 5.

## Reproduce the checks

Run from this directory with Python 3.10 or newer and the [pinned Lean 4.28.0 toolchain](lean-toolchain). There are no Mathlib imports or package downloads once the toolchain is installed. Start from a clean checkout. A C toolchain builds the optional compiled replay.

```sh
lake build
python3 -B audit.py
lake env leanchecker --fresh -v Manuscript
```

These commands build the shared mathematics, check the numerical inputs against the certificates and run the [endpoint and mutation tests](Tests.lean). The final command replays the manuscript library and its dependencies, including `LocalBounds`, in a fresh kernel environment. The large generated proof modules have separate build commands.

[**Build and audit the search proofs**](kernel/README.md) for the exhaustive computations up to width 57. Axiom reports and proof coverage answer different questions. A theorem can have a clean axiom list and still have an unproved hypothesis.

- [Shared proof and fresh kernel replay](evidence/core-audit.txt)
- [Clean rebuild from the public repository](evidence/public-replay.txt)
- [First window](evidence/small-audit.txt)
- [Both shorter windows](evidence/short-audit.txt)
- [Long search inputs](evidence/long-input-audit.txt)
- [Long search build log](evidence/long-build.txt) and [complete proof and axiom audit](evidence/full-audit.txt)

Each audit traverses all declarations in the imported project modules and rejects project axioms and any transitive axiom outside `propext`, `Classical.choice` and `Quot.sound`. The printed theorem types display their premises. Earlier audit files show intermediate statements with open hypotheses. The [final audit](evidence/full-audit.txt) supersedes the [intermediate prefix check](evidence/long-prefix-audit.txt). Verification took place locally.

### Paper tables and saved transcripts

```sh
python3 -B records/check.py
```

[Recorded.lean](records/Certificates/Recorded.lean) reads the original files using `include_str`. [The comparison](records/Certificates/Transcripts.lean) retains the numerical rows from both files, checks the root correspondence and compares all 88,452 pairs of counts. It checks the number of leaves per root, bounds on the number of children, the entries of `coverage.tsv`, their weighted sum and the seven pairs of totals printed in Section 4. See the [separate audit](evidence/transcripts-audit.txt).

Two matching files could agree on an incorrect intermediate count. These checks establish consistency. The proof of the bounds does not import the reported counts.

### Separate compiled replay

```sh
python3 -B coverage.py --jobs 4
```

This runs the Boolean functions of [Engine.lean](LocalBounds/Engine.lean) in chunks. Both searches passed. The driver requires an ordered transcript with one success per root, checks exit codes and compares source and binary hashes before and after execution. The digest of success lines identifies the transcript. It cannot authenticate intermediate states. These compiled runs rely on the compiler and execution environment. They supply no axioms to the Lean proofs.

## Guide to the mathematics

1. [Order.lean](Manuscript/Order.lean) proves the exact order of 4, the valuation identity and uniqueness of the position and label. [Span.lean](Manuscript/Span.lean) proves the equivalence to a contiguous block of passing positions, including the period overlap.
2. [Arithmetic.lean](Manuscript/Arithmetic.lean) derives the affine recurrence of method A, the two surviving digits, integer size estimates and telescoping identity. [Words.lean](Manuscript/Words.lean) derives method B at the actual exponents, including both carries in the high word.
3. [Histories.lean](Manuscript/Histories.lean) proves that a viable child has a viable parent. At **every** depth from the root onward, the two mathematical live-label counts agree for corresponding roots. [InitialGroups.lean](Manuscript/InitialGroups.lean) gives a kernel-checked witness at each of the 2,187 short and 81 long roots. [Coordinates.lean](Manuscript/Coordinates.lean) checks the depth-57 coordinates from both original transcripts against the 260 and 620 listed starts.
4. [Seeds.lean](LocalBounds/Seeds.lean), [Pruning.lean](LocalBounds/Pruning.lean) and [Coverage.lean](LocalBounds/Coverage.lean) transport any qualifying set of distinct positions through the original search. [The additional kernel calculation](kernel/README.md) uses bit sets to check many choices simultaneously.
5. [Tail.lean](LocalBounds/Tail.lean) and [Endgame.lean](LocalBounds/Endgame.lean) handle the common lifts. [Chain.lean](LocalBounds/Certificates/Chain.lean), [Pages.lean](LocalBounds/Certificates/Pages.lean) and [Report.lean](LocalBounds/Certificates/Report.lean) check that the rows are genuine and distinct, each step gives exactly the next list, all 43 counts agree and all three lifts fail for each of the nine terminal groups. Initial coverage makes each subsequent census exhaustive.

The proof does not certify the C++ binaries, their actual counts of intermediate search nodes or the supplementary historical comparisons. No bound uses the telescoping sum as evidence of complete pruning. The [manuscript](../paper.tex) and numerical certificates are preserved as submitted. Its description of Lean verification predates this supplement. See the [contribution statement](../AI_DISCLOSURE.md) and [license](../LICENSE).
