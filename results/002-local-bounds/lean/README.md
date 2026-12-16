# Lean verification of the local bounds

[Paper](../paper.pdf) · [Theorem statements](LocalBounds/Results.lean) · [Axiom audit](Audit.lean) · [Compiled replay](evidence/compiled-coverage.txt)

**What has been checked.** Lean proves the sharp maximum of three at 63 ternary digits in every window of 50,001 or 50,002 exponents. This includes all normalized nonzero 3-adic multipliers. For ordinary powers, three examples recur arbitrarily far out and four can pass at 62 digits. The other rows have formal reductions to explicit, finite computations. The compiled Lean program passed both complete searches.

| Window lengths | Digits and maximum | Coverage up to digit 57 | Remaining digits, witnesses and sharpness examples |
|---|---|---|---|
| 50,001 and 50,002 | 63 gives 3 | [Kernel proof](kernel/VerifiedSmall.lean) | Kernel proof |
| 250,001 and 250,002 | 85 gives 3 | Compiled Lean, `ShortOK` in the theorem | Kernel proof |
| 9,565,939 and 9,565,940 | 57–62 give 5, 63–101 give 4 | Compiled Lean, `LongOK` in the theorem | Kernel proof |

The [core audit](evidence/core-audit.txt) and [small-window audit](evidence/small-audit.txt) print the types and axiom dependencies separately. A clean axiom list alone cannot discharge a hypothesis. The kernel proofs here use at most `propext`, `Classical.choice` and `Quot.sound`. The larger calculations run via [Replay.lean](Replay.lean) require trust in compilation and execution. No assertion about their output is added to the kernel.

## Read the statements

- [Windows.lean](LocalBounds/Windows.lean) counts the actual exponents in the half-open interval $[a,a+W)$. The theorem `mem_hits_digits` says that digit $j$ of $u2^n$ is at most 1 for each $j<L$. The bound $B$ on half-offsets is inclusive, so the lengths $2B+1$ and $2B+2$ are both covered.
- [Multipliers.lean](LocalBounds/Multipliers.lean) represents a 3-adic integer by its coherent least residues. The lemmas `order_exists`, `order_unique` and `mem_passing` justify stripping the zero digits before counting. This construction uses only the Lean standard library.
- [Results.lean](LocalBounds/Results.lean) defines `Sharp W L c`. It includes the universal upper bound and equality for ordinary powers in arbitrarily late windows. `theorem_one` gives the four rows. `ordinary_corollary` uses all digits. In the longest window the latter only puts the maximum between three and four.
- [Witnesses.lean](LocalBounds/Witnesses.lean) proves all five ordinary-power examples by binary modular exponentiation. In particular `minimal_small`, `minimal_short` and `minimal_long` rule out every smaller width for the respective caps of 3, 3 and 4. We make no minimality claim for the cap of 5.
- [VerifiedSmall.lean](kernel/VerifiedSmall.lean) contains `small_verified` and `small_full` without search hypotheses. These require generating the search proof below.

No theorem here asserts that only finitely many ordinary powers avoid the digit 2.

## Reproduce the checks

Run from this directory with Python 3.10 or newer and the [pinned Lean 4.28.0 toolchain](lean-toolchain). There are no Mathlib imports or package downloads once the toolchain is installed. Start from a clean checkout to avoid relying on existing build products. A C toolchain is needed for the compiled replay.

```sh
lake build
python3 -B audit.py
lake env leanchecker --fresh -v LocalBounds
```

The audit checks the source tables against the original TSVs, runs [negative and endpoint tests](Tests.lean), checks the public statements and scans every declaration in every imported project module for transitive axioms. The final command replays the core library and its imported declarations into a fresh Lean environment. This uses Lean's own kernel. It does not replay the separately generated search modules.

```sh
python3 -B coverage.py --jobs 4
```

This runs the exact Boolean functions in [Engine.lean](LocalBounds/Engine.lean), in chunks. For each case the driver requires a complete ordered transcript with exactly one success line per root, checks the return codes and compares the sources and binary before and after execution. The transcript digest summarizes the root indices and success markers. It cannot authenticate intermediate search states. The binary hash is platform-specific. The long replay can take tens of minutes.

### Kernel proof for 50,001 and 50,002

```sh
python3 -B kernel/prove.py --case small --jobs 4 --rebuild
python3 -B audit.py --case small
```

The first command generates ordinary Lean modules inside `.lake/small/`. It proves each initial interval of positions, checks the filters, evaluates all 2,187 roots with `decide +kernel`, and joins the subproofs into one equality. The second command checks the final theorem against this proof and audits the imported declarations, including all generated modules. The computation is substantially more demanding than the compiled run. Reduce the job count if memory is tight. Without `--rebuild` the driver can resume a local run by comparing proof input and object digests. Only reuse your own build products.

## Why the search suffices

1. [Powers.lean](LocalBounds/Powers.lean) constructs a representative power of 4 for every residue congruent to 1 modulo 3. It proves the recurrence needed for arbitrarily late starts. The argument needs existence and avoids a discrete-log oracle.
2. [Seeds.lean](LocalBounds/Seeds.lean) proves that a candidate in the first period or its overlap has an initial row. [Pruning.lean](LocalBounds/Pruning.lean) transports any qualifying set of distinct positions through removal of impossible endpoints and through the common next digit. The candidates need not be consecutive in a parent list.
3. [Coverage.lean](LocalBounds/Coverage.lean) proves `check_sound`. If all roots return true, every qualifying group at depth 57 lies inside a listed row with the right starting residue. The proof accepts overestimates and never uses a claimed count of visited nodes.
4. [Tail.lean](LocalBounds/Tail.lean) and [Endgame.lean](LocalBounds/Endgame.lean) handle all 260 short and 620 long rows. The kernel tests every required common lift and rules out the larger clusters at the stated widths.
5. [Chain.lean](LocalBounds/Certificates/Chain.lean), [Pages.lean](LocalBounds/Certificates/Pages.lean) and [Report.lean](LocalBounds/Certificates/Report.lean) separately check that every listed group really passes, the rows are distinct, every transition produces exactly the next list, all 43 counts agree and all three lifts of each of nine terminal groups fail. Given initial coverage, the lists are exhaustive at every reported depth. The original C++ traversal statistics are outside this claim.
6. [Fast.lean](LocalBounds/Fast.lean) and [Blocks.lean](LocalBounds/Blocks.lean) justify the optimized kernel computation and the composition of adjacent proof intervals. The Python generator proposes data and proof terms. The final conclusion has no assumption about that generator.

The [manuscript](../paper.tex) describes the original submission before this Lean supplement. The paper and numerical certificates remain unchanged. See the [contribution statement](../AI_DISCLOSURE.md) and [license](../LICENSE).
