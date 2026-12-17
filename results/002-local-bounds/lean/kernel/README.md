# Checking the exhaustive searches in Lean

[Published verification status](../README.md) · [Original search](../LocalBounds/Engine.lean) · [Combined statements](Conclusions.lean)

Run the commands below from the **`lean/` directory** of a fresh checkout. Use the pinned Lean toolchain, Python 3.10 or newer and, for the long proof, a C++17 compiler. No package downloads are needed after installing the toolchain. These computations can run for hours or days. The generated modules stay in `.lake/`. The public repository includes the generators, mathematical proofs, input data and audit records. It omits the large generated modules and local caches.

### Resource use in the recorded run

The long calculation used up to ten concurrent Lean jobs and took about 21 hours from the first block run to the last join. The proof builds overlapped. Their durations do not add to elapsed time. The [log](../evidence/long-build.txt) identifies the resumed job. The long proof directory occupied about 45 GiB, including 17 GiB of generated source. Allow extra space for the other searches and the build.

The final audit took about 15 minutes on this machine and its largest process used about 30 GiB of resident memory. Lowering `--jobs` reduces peak memory during block generation. The final join still imports the complete proof. For a smaller check, try a single root.

## Rebuild

Start with the [common checks](../README.md). Each case has a separate output directory. The two shorter windows can be proved together using the `short` case. The independent `small` proof gives a second route to the first row.

```sh
python3 -B kernel/prove.py --case small --jobs 4 --rebuild
python3 -B audit.py --case small

python3 -B kernel/prove.py --case short --jobs 3 --rebuild
python3 -B audit.py --case short

python3 -B kernel/prove.py --case long --jobs 4 --rebuild
python3 -B audit.py --case long
```

The last pair checks the 9,565,938 positions in the period and its overlap and proves what enters each of the 81 long roots. In [VerifiedLong.lean](VerifiedLong.lean), `long_checked_iff` states exactly what would still have to be established to prove the original Boolean equality.

### Long roots

Use [wide/run.py](wide/run.py) for the remaining search. For a limited trial check just the first root. The interval is half-open. Each `S` module contains 6,561 groups of labels. There are 81 such modules per root. The extra progress item is the input proof.

```sh
python3 -B kernel/wide/run.py --first 0 --stop 1 --jobs 3 --rebuild
python3 -B kernel/wide/check.py --first 0 --stop 1
```

A complete build also needs the short proof. To reproduce the two versions of the reduction used in the recorded runs, use the original batch function on roots 0 through 5 and the equivalent specialization on the others.

```sh
python3 -B kernel/wide/run.py --first 0 --stop 6 --classic --jobs 3 --rebuild
python3 -B kernel/wide/run.py --first 6 --stop 81 --jobs 3 --rebuild
python3 -B kernel/wide/check.py
```

One can instead run `python3 -B kernel/wide/run.py --jobs 3 --rebuild` for the specialization throughout. This changes the source digests for the first six roots. [Quick.batch_eq](wide/Quick.lean) proves equality on every input. Both paths use Lean's kernel.

[wide/check.py](wide/check.py) rebuilds the range join from all individual root modules. For a prefix shorter than 81, add `--with-short` to combine it with the short theorem and show the precise remaining range. Only the whole interval `[0,81)` can build [VerifiedWide.lean](VerifiedWide.lean). The [full audit](../evidence/full-audit.txt) checks all 6,561 blocks, compares the sources and objects for 13 shared modules, and prints the final conclusions and their transitive axioms.

### Resuming and checking integrity

Omit `--rebuild` to resume the same case, options and interval. If desired, a text file passed via `--limit-file` can cap the number of concurrent jobs at any integer from 1 to `--jobs`. Each time a job finishes the long driver reads the cap again. Do not run overlapping builds in one checkout.

Use the build cache only for work you generated yourself. An `.ok` file records digests, not a proof of how an object file was made. For a fresh verification use a clean checkout, generate the objects from source and then run the audit. The drivers check source and object digests, and the audit regenerates the proof terms around the proposed numerical hints. In the long audit the per-root SHA-256 input is the concatenation of `module name || NUL || raw SHA-256 of source` in the order `Input`, blocks 0 through 80, `Root`. The source digests are for comparing builds. The Lean terms establish coverage.

## What a proof block verifies

1. **Initial positions.** [LongInputs.lean](LongInputs.lean) proves that contiguous segments concatenate to the whole period and overlap. [Bridge.lean](wide/Bridge.lean) checks the candidate positions, carries, slopes, inverse masks and order. An input cannot silently omit a position.
2. **Label digits.** [Batch.lean](wide/Batch.lean) divides a label into its next ternary digit and the remaining word. The three children use the same digit on every row. Each branch cut supplied as data must equal the result of splitting its parent. The short search takes six digits after width 19 and the long one takes twelve.
3. **Bit sets.** For a row with affine word $q+wu$, [Masks.lean](wide/Masks.lean) certifies the rotations that detect possible values of $u$ modulo $3^{11}$. Multiplication by the inverse of $w$ turns the allowed ternary words into positions in the bit set. [Events.lean](wide/Events.lean) proves that the required cluster cannot disappear from the resulting masks.
4. **The inclusive endpoint.** In the long case sort by position modulo $B$, with the later period first in a tie. If two positions lie on opposite sides of the period boundary, the later position minus $B$ is at most the earlier one precisely when their distance is at most $B$. The tie permits equality. A qualifying group in this order consists of later-period hits followed by earlier-period hits, including at least one earlier hit. For the short case [MidSound.lean](wide/MidSound.lean) keeps an overestimate until the exact span test.
5. **Sparse certificates.** [Transfer.lean](wide/Transfer.lean) checks that each proposed list of surviving indices encodes the exact intersection with the first mask. It then tests five more digits. Slot collisions can add candidates. They cannot remove a real one. The fallback must account for all remaining possibilities. [Finish.lean](wide/Finish.lean) restores the ordinary position order and passes the surviving cases to the exact recursion through width 57.
6. **Conclusion.** [MidRoot.lean](wide/MidRoot.lean) and [Collect.lean](wide/Collect.lean) convert the search proofs to `Covered`. This means every qualifying group is contained in a recorded row with the right first unit. The separate [census proof](../LocalBounds/Certificates/Chain.lean) supplies the other direction, and [Report.lean](../LocalBounds/Certificates/Report.lean) shows each list of offsets is exact.

The [Python](middle.py) and [C++](wide/codes.cpp) programs propose numbers. [Literal.lean](wide/Literal.lean) constructs ordinary Lean data from those numbers. The kernel checks the equalities and proof terms. There is no assumption that either generator, the original C++ searches or the compiled Lean replay returned the correct answer.

[Adversarial tests](wide/Tests.lean) exercise an inclusive boundary, a reversed tie, a group wholly in the second period, incorrect or absent sparse indices, a missing fallback, altered masks, a wrong carry and an omitted input row. [MidTests.lean](wide/MidTests.lean) and [LongTest.lean](wide/LongTest.lean) each check a real batch of 27 hints and reject a replacement of all 27 by zero.
