# Verification record for IV

18 December 2026 · macOS arm64 · local verification

## Inputs

The primary compiler was Lean 4.12.0 at `dc2533473114eb8656439ff2b9335209784aa640`. The [lock file](../lean/lake-manifest.json) pins eight Git dependencies including Mathlib `809c3fb3b5c8f5d7dace56e200b426187516535a`. The additional checker came from Lean 4.36.0 at `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`.

## Recorded runs

All times are UTC. These local runs can be repeated using the [verification guide](../VERIFICATION.md).

| Time | Work | Outcome |
|---|---|---|
| 05:14:04–05:14:45 | Standalone Lean 4.12.0 replay with pinned dependencies | Build, audit and statement tests passed |
| 05:31:31–05:32:31 | Fresh standalone build and Lean 4.36.0 replay of the export | All three checks passed |
| 05:33:05–05:40:15 | Separate dependency rebuild using [the source helper](../checks/source.py) | Success with 775 Lake jobs. No prior dependency Lean objects. Existing ProofWidgets JavaScript resources were used. |
| 05:50:05–05:50:59 | Final report generation with unsafe and partial implementation helpers distinguished | Classification matched a separate count. The printed axioms, proof export and checker result were unchanged. |

The [replay output](replay.txt) starts at the compiler identification in the report generation run. The preliminary message about the absent distribution manifest is omitted. The manifest was created after the reports. For fresh verification use the normal comparison mode without `--emit`.

## Results and interpretation

* The [primary inventory](audit.txt) covers 15 logical modules including `Contracts` and the umbrella import. It lists 217 safe declaration roots, comprising 183 theorems and 34 definitions. The 40 separately listed implementation helpers comprise 36 unsafe declarations and four partial ones. The inventory counts 18 additional compiler names by module. Neither unsafe nor partial code occurs in the logical closure. The audit driver is outside the root inventory.
* The closure included 3,380 constants. The empty-environment replay at trust zero used 3,378 kernel inputs, with quotient primitives accounted for separately. The declaration and body comparisons and all eight dependency checks passed.
* The only axioms in the closure were `propext`, `Classical.choice` and `Quot.sound`. Of 42 [printed reports](printed-axioms.txt), 31 show all three, five show `propext` and `Quot.sound`, and six show `propext` alone. All five changed theorem assignments failed by type mismatch while the original assignments compiled.
* The [additional checker](secondary.json) accepted the exported proofs of all 42 theorem probes and rejected a separate control that supplied a proposition as its own proof. The 3.1.0 export in this run had 276,548 lines and 14,073,527 bytes. Its observed SHA-256 was `6f024722bc41c43e264abcced508c47964f65f59fd6a71382219e332a2111925`. The export is regenerated on demand. The verifier checks the inventory and type checking, without requiring identical export bytes on every installation.
* Lean 4.36.0 checks exported terms using a kernel related to the primary one. A separate experimental attempt with the Rust checker Nanoda on the IV export ended without a verdict or diagnostic. No Rust validation of IV is claimed.
* The [arithmetic summary](cases.json) and [case file](cases.tsv) cover 7,798 small cases and 160 boundary cases. Both methods agreed. The first embedded table contains 303 witnesses and two exceptional corners. The refined table has 298 witnesses, five separate cells and the same two corners. Both tables have 52 rows.

The infinite families, sharpness statements and finite reductions are proved in Lean. The Python arithmetic supplies a separate check, with no role as a trusted input to the theorem. The paper and comparisons with earlier work require separate judgment. No human referee or external verification service has reviewed this package on our behalf.
