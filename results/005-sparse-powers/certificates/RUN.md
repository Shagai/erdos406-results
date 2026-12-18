# Verification record for V

18 December 2026 · macOS arm64 · local verification

## Inputs

The compiler was Lean 4.36.0 at `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`. The local release archive `lean-4.36.0-darwin_aarch64.tar.zst` had SHA-256 `49acada8749ad1343eff1224a3d2510ac61ed53363d37b5e738e8c587e7deabd`. See [the lock file](../lean/lake-manifest.json) for the ten Git revisions, including Matveev `4ecdc9f1dc6bac40a7f61ca41f620b176704e550` and Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. The external theorem used is `Matveev.matveev_thm22`. The dependency supplies its proof.

## Recorded runs

All times are UTC. These are local observations, with reproduction instructions in the [verification guide](../VERIFICATION.md).

| Time | Work | Outcome |
|---|---|---|
| 04:40:53–05:14:42 | Fresh dependency build at the Matveev revision using `lake --no-cache build Matveev.Thm22 Matveev.Cor23Numerics` | 8,061 jobs, success. Upstream warnings included import style. |
| By 05:15:26 | Build check for all 31 direct external import targets | Success |
| 05:22:16–05:27:13 | Fresh local proof build including signed words, shifts and runs | Full audit and 14 statement mutations passed |
| 05:29:02–05:38:58 | Standalone build with the locked dependencies, fresh audit and Rust replay | All three reports generated and compared with the stored copies |

The [replay output](replay.txt) starts at the compiler identification of the final generation run. The preliminary message about the absent distribution manifest is omitted. The manifest was created after the reports. Run the verifier without `--emit` to check the reports in this distribution.

## Results and interpretation

* The [primary inventory](audit.txt) covers 47 logical modules including `Contracts` and the umbrella import. Its 769 safe declaration roots comprise 688 theorems and 81 definitions. There were 89 additional compiler names reported by module and no unsafe implementation roots. The audit driver itself is outside this inventory.
* The closure included 84,441 constants. The empty-environment replay at trust zero used 84,438 kernel inputs, with quotient primitives accounted for separately. It matched the declarations and their available bodies. The only axioms were `propext`, `Classical.choice` and `Quot.sound`. All 20 [printed reports](printed-axioms.txt) show those three. All 15 recorded dependency checks passed.
* Each of the 14 modified assignments failed by type mismatch, with the corresponding unmodified assignment accepted. This checks that the statements are specific. It cannot prove that a stronger theorem is false.
* The [second check](secondary.json) covered all 20 theorem probes and their exported dependencies. Nanoda 0.4.17 reported **85,340 declarations with no errors**. Both negative controls were rejected. The exporter may include additional members of inductive families. This count and the primary audit count have different definitions.
* The 3.1.0 export had 15,725,579 lines and 843,872,254 bytes. Its observed SHA-256 was `e376ecd48497e449e70c4a25476e7124dca59491f4dc7ae18f56ee1e11eafbdb`. The export is regenerated on demand. Internal binder identifiers can vary with build history. The verifier checks its contents and successful type checking, without requiring a byte-identical export.
* [Exact arithmetic](numbers.json) includes the 12-group head, the `1/500` tail allowance and a strictly positive margin below `99/100`. Separate checks included 1,024 tiers, 114,814 signed inputs including 476 total cancellations, 20,475 clean-word shift comparisons and 1,025 ordinary powers. The [charges](charges.tsv) and [ordinary examples](ordinary.tsv) can be recomputed with only Python.

The formal proof supplies summability as well as each infinite-sum inequality, and finiteness as well as each cardinality estimate. No external analytic conjecture is assumed. The sample calculations, correspondence of the paper to the formal statements and comparison to previous work are separate from type checking. No human referee or external verification service has reviewed this package on our behalf.
