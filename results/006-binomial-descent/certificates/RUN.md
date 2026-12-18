# Verification record for Submission VI

**18 December 2026 UTC · Local build and kernel replay passed · Result VI**

The main claim is a necessary condition on a least new clean power. The proof of descent applies without minimality. Read [the statements](../lean/Contracts.lean) and [the verification procedure](../VERIFICATION.md) before interpreting these numbers.

## Primary build

The dependency build began at 10:26:13 UTC and finished by 10:38:25 UTC. The isolated source build took 729.67 seconds. The cold package run that generated the proof reports ran from 10:42:30 to 10:45:44 UTC and took 193.84 seconds. Both exited successfully. Timings describe this host and concurrent workload.

| Input | Recorded value |
|---|---|
| Host | macOS, Apple silicon |
| Lean | 4.12.0, commit `dc2533473114eb8656439ff2b9335209784aa640` |
| Lake | 5.0.0-dc25334 |
| Mathlib | `809c3fb3b5c8f5d7dace56e200b426187516535a` |
| Dependency checkouts | 8 exact revisions in [lake-manifest.json](../lean/lake-manifest.json) |
| Dependency objects | 0 before build, 1,210 after, including 994 Mathlib modules and 1 local import aggregator |
| Project compilation | Empty object directory, `-t0 -j2 -DwarningAsError=true` |
| Arithmetic and orchestration | CPython 3.14.6, standard library |
| PDF rendering | CPython 3.12.16, ReportLab 4.4.9, pdfTeX 1.40.25, TeX Live 2023 |

The [input record](dependencies.json) gives Git tree IDs, local archive digests, executable digests, direct imports and hashes of 17 ProofWidgets JavaScript resources. The [dependency log](dependency-build.txt) ends at Lake's successful completion. The build used fresh Git archives for the imported libraries, including the Lean sources of ProofWidgets. No Mathlib object cache was imported. The compiler, its bundled libraries and the JavaScript resources were already installed. Other platforms may produce different binary and tar digests.

## Logical checks

| Audit | Result |
|---|---:|
| Imported project modules, including the import-only library and contracts | 9 |
| Logical declarations checked individually | 393 |
| Theorems within those declarations | 337 |
| Definitions, constructors, inductive types and recursors | 40, 8, 4, 4 |
| Execution helpers listed separately, unreachable from proof roots | 37 |
| Constants in the transitive closure | 8,271 |
| Kernel inputs before automatic creation of the other quotient primitives | 8,268 |
| Constants compared after replay in an empty environment at trust level zero | 8,271 |
| Named dependency checks | 23 |
| Main statements separately reaching all 256 batches | 4 |
| Direct public axiom reports | 12 |

The [complete inventory](audit.txt) reports 63 logical roots using no axioms, 27 using only `propext`, six using `propext` and `Quot.sound`, and 297 using all three permitted axioms. The [twelve direct reports](printed-axioms.txt) each list exactly `propext`, `Classical.choice` and `Quot.sound`. No extra axiom, proof placeholder or native computation axiom was accepted.

The four primitive quotient declarations are `Quot`, `Quot.mk`, `Quot.lift` and `Quot.ind`. During replay the kernel creates them together. They are recorded separately from axioms. The 37 execution helpers in the certificate module comprise 36 compiler-stage definitions and one partial execution helper. The audit rejects any such dependency in a logical proof. The audit driver itself is a checking program and is outside the proof inventory.

## Finite evidence and controls

| Check | Evidence |
|---|---|
| Half-grid coverage | [256 batches of 32 entries](../lean/BinomialDescent/Table.lean) and 255 interval joins |
| Per-record lookup | [8,192 CSV rows](records.csv) with table lines and twelve direct positive examples |
| Classification | [5,066 forward, 3,114 backward, 12 block](table.txt). Of the twelve, one supplies factor 4, seven supply factor 256, four supply a nontrivial odd divisor. |
| Second calculation | [Reduced fractions, reverse long division, 4,083 direct binomial values and further controls](independent.txt) |
| Boundary examples | [Known powers, exponents 9–16, two paths and the odd factor](examples.txt) |
| Regeneration | [Table](table.txt) reproduced byte for byte, 253,793 bytes, SHA-256 `30d75aabb08161723d32778b1196319a9741a0afb8885a7af5db308f4837fd28` |
| Lean controls | [Twelve matching types accepted and all twelve altered types rejected. Five original records accepted and five damaged records rejected.](controls.json) |
| Direct selection search | [27 positions split into 13 and 14](finite.json). All 8,192 fractions checked, 320,737 positive pairs in the first half, twelve matching minima and 6,561 short control words. |
| Python controls | [Six malformed records rejected](table.txt) |

The CSV index and direct finite search were added after generating the three proof reports and checked separately. The final verifier reruns both. These local calculations use distinct representations of the same mathematics. No independent human or external verdict is asserted.
