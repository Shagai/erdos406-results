# Recorded verification · 17–18 December 2026 UTC

**The complete Lean proof passed.** It discharges the finite search inside the kernel. The top-level results have no hypothesis about a table, a period, a file, a program, or a previous submission. This is a local verification record. There has been no external peer review of this package.

## Source build

The main proof was built in a new scratch directory from its Lean sources and the included tree. Arithmetic modules, finite batches and joins were built in stages. Earlier results of this same run were reused after digest checks as more branches became available. The source index and build ledger describe a single complete proof build.

| Observation | Recorded value |
|---|---|
| Platform and toolchain | Apple ARM64, Lean 4.28.0 release, `7e01a1bf5c70fc6167d49c345d3bf80596e9a79b` |
| First module started | 17 December, 14:20:12 UTC |
| Last main theorem module completed | 18 December, 02:59:22 UTC |
| Elapsed through the main source build | 12 hours, 39 minutes, 10 seconds |
| Full audit including dependency counts completed | 18 December, 03:01:39 UTC |
| Main proof | 12 hand-written modules and 6,695 generated modules |
| Numerical proof modules | 6,049 |
| Generated composition modules, including the last join | 646 |
| Main source index SHA-256 | `54c6631fa6d3f72edecd8169eae96faa0d25740fb0064c4fed8ae1bb25b03d6c` |
| Decompressed computation tree SHA-256 | `9c0d24ff43f71fa9e9286946078395575ad57865b58c1435b3b983c42600188b` |

The long batch series used up to ten single-threaded Lean processes. Two additional jobs overlapped for the middle tests, and some joins overlapped with the final batches. Peak resident memory was not measured. The generated source directory used about 180 MiB and the compiled modules used about 2.4 GiB locally. Use additional space for scratch files. Elapsed times depend on concurrency, memory and the local toolchain. Adding the per-module durations would double count the overlapping jobs.

## Computation and coverage

The theorem proof covers 2,975,267,648 visits across the six stages when the initial period is counted in full. This is a sum of per-stage class counts. The same exponent can contribute to several stages. The proof lifts residue classes of an unbounded exponent and uses a final common step of 1,372,407,555,178,746,823,234,680.

| Batch | Checks grouped into modules | Modules | Completion UTC |
|---|---:|---:|---|
| Low 13 | 1,458 intervals | 23 | 17 Dec 14:30:19 |
| Length 72 | 4,096 classes | 683 | 18 Dec 01:12:31 |
| Length 78 | 91,411 classes | 2,857 | 17 Dec 23:58:29 |
| First joint rejections | 92,512 classes | 181 | 17 Dec 14:35:51 |
| Length 54 | 7,514 classes | 314 | 17 Dec 15:23:46 |
| Low 19 | 188,043 classes | 735 | 17 Dec 17:29:09 |
| Length 108 | 643,050 classes | 1,256 | 18 Dec 02:57:29 |

All 1,028,084 local checks and 292,522 named node or interval proofs were found in the transitive dependency graph of `Ones.coverage`. The separate source and object ledger includes all 6,707 modules. [Read the precise counting convention.](README.md)

## Logical checks

All five coverage and result roots and all six Mathlib bridge reports contain exactly `propext`, `Classical.choice` and `Quot.sound`. Across the 136 recorded reports, 61 use all three, 36 use just `propext` and `Quot.sound`, 27 use only `propext`, and 12 have no axioms. The [core reports](core-axioms.txt), [main reports](axioms.txt) and [Mathlib reports](bridge-axioms.txt) are separate.

* Four exact external [type contracts](../lean/Contract.lean) compiled. Four deliberately changed versions were [rejected](contracts.txt). No changed statement is treated as a disproof.
* The controls detect omitted or altered classes and test the preperiod, positive zero representative, small solutions, and examples in the paper.
* The auxiliary `leanchecker` replay used a fresh environment for `Ones.Consequences` and its imports. It replayed `OnesRun.Root` and `Ones.Main` against their completed imports. These use the same kernel as the proof build.
* The optional [Mathlib adapter](../lean/Bridge.lean) compiled against a locally prebuilt Mathlib checkout at `8f9d9cff6bd728b17a24e163c9402775d9e6a365`. It identifies the finite digit list with canonical digits and proves the clean-digit condition in both directions.

## Arithmetic and manuscript checks

The original C++17 program reproduced the cap-52 and cap-54 transcripts. The instrumented cap-54 program regenerated the entire 23,004,913-byte decompressed certificate. A second implementation using GMP reproduced every one of the 1,034,140 tagged records byte for byte and returned the same counts, minimum and representative. The tagged data alone have SHA-256 `db27ac69687395a2a9f19fd86ad29a6e511cf31269e9fcaa2ea3e72acec470fb`.

Apple Clang 21.0.0, GMP 6.3.0 and Python 3.14.6 were used locally. The undefined-behavior sanitizer covered the original control adapter. The optimized exhaustive programs were separate runs. The [arithmetic output](arithmetic.txt) combines the default and GMP-only invocations. The [manuscript checks](manuscript.txt) validate the displayed period steps, lifting factors, stage counts and specific numerical examples.

The exact intermediate counts and the last-stage minimum of 62 are numerical observations. The proved assertion is the digit-sum lower bound of 56 and its consequences. The computational programs themselves remain outside the formal proof. Finiteness of the Erdős set remains open.
