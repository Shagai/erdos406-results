# Verification guide for Result IV

## From the package root

Use Python 3.10 or later. The verifier uses only the standard library. A quick run checks every distributed file against [SHA256SUMS](SHA256SUMS) and recomputes the finite records in [checks/cases.py](checks/cases.py).

```sh
python3 -B verify.py --quick
```

The manifest covers the distributed files except itself. It detects damage relative to that manifest. Authenticity requires a separately trusted copy or digest. There is no public signature.

## Full Lean run

Use Git and Lean **4.12.0**, compiler commit `dc2533473114eb8656439ff2b9335209784aa640`. The exact Mathlib commit is [809c3fb3](https://github.com/leanprover-community/mathlib4/tree/809c3fb3b5c8f5d7dace56e200b426187516535a). The [toolchain](lean/lean-toolchain), [project](lean/lakefile.toml) and [lock file](lean/lake-manifest.json) pin the inputs. Leave the lock file in place.

With Elan or that compiler and Lake on `PATH`, the standard route is

```sh
(cd lean && lake build FirstTwo)
python3 -B verify.py
```

The first command can use the network to populate dependencies. With a prepared project, run just the second command. The verifier checks all eight Git revisions, rejects tracked dependency edits and discards the project's own Lake build directory from the import path. A matching revision alone does not authenticate precompiled objects.

### Optional source rebuild of the dependencies

If a separate rebuild of the dependency cone is wanted, [checks/source.py](checks/source.py) uses `git archive` at the eight pinned revisions, makes a fresh Lake project and builds the three direct Mathlib imports. It uses the existing ProofWidgets JavaScript resources when present. It refuses pre-existing Lean objects in those snapshots. An empty output path outside the package is required. Here `mktemp` makes the parent only.

```sh
work=$(mktemp -d)
python3 -B checks/source.py "$work/deps"
python3 -B verify.py --deps "$work/deps/.lake/build/lib"
```

Supply `--packages /path/to/packages` to the first script for an alternative directory of prepared dependency checkouts. `--deps` on the verifier takes a dependency-only Lean search path, bypasses Lake and leaves the source provenance of those dependencies to the caller. Neither route uses prior local proof objects.

## What the main verifier checks

1. [FirstTwo.lean](lean/FirstTwo.lean) imports the mathematical library. The checker builds the entire local import graph in a new directory with `lean -t0 -j2 -DwarningAsError=true`. The proof sources are screened for placeholders, added axioms and native shortcuts.
2. [Contracts.lean](lean/Contracts.lean) checks the statements in terms of natural numbers, modular arithmetic and ordinary `Nat.digits` lists. Read `list_first` for the quantifier order. It chooses one position before quantifying over exponents in the progression.
3. [Audit.lean](lean/Audit.lean) enumerates every logical declaration in the imported local modules, checks ownership and reports the axioms of each. The driver is verification code and is excluded from the root list. The inventory distinguishes 36 unsafe code-generation helpers and four partial implementations. Both classes are forbidden anywhere in the logical closure.
4. A separate traversal reads types, values including theorem proofs and opaque bodies, projections, inductive families and recursor rules. It rejects unresolved terms, unsafe or partial dependencies and axioms outside `propext`, `Classical.choice` and `Quot.sound`. The quotient primitives are handled separately. The closure is replayed in an empty Lean environment at trust zero. The checker compares names, universe parameters, declaration kinds, types and available bodies.
5. Eight reachability checks include the ordinary digit interpretation and the prefix theorem. The verifier separately runs `#print axioms` for every statement probe. It compares the normalized inventory and printed reports with the certificates.
6. Matching reapplications of five statements must compile. Altering the offset 25, the late offset 19, the prefix offset 27, the exceptional exponent 8 or the progression modulus must cause the expected type mismatch. This tests the specificity of the statements. It is separate from proving sharpness.
7. The Python calculation checks all 7,958 cells using modular powering and a second cubing recurrence. It also parses each of the two compressed Lean tables. That comparison is outside the logical proof.

## Additional kernel check

The following optional command needs the complete **Lean 4.36.0** distribution alongside the primary 4.12.0 toolchain. Supply its root directory, containing `bin` and `src`. Keep 4.12.0 selected for the project.

```sh
python3 -B verify.py --second-check /path/to/lean-4.36.0
```

[checks/second.py](checks/second.py) verifies the 4.36.0 release commit and the exact hash of [LeanExport/Basic.lean](https://github.com/leanprover/lean4/blob/611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9/src/LeanExport/Basic.lean). It adapts the exporter to 4.12.0 in a temporary directory, keeping the upstream notice. It changes module syntax, collection APIs, let-expression handling and JSON calls, then adds a driver restricted to `Contracts`. The exported data retain their original compiler identifier.

The script checks that all 42 theorem names have proof records, verifies the exported axiom list and runs `leanchecker --from-export` in 4.36.0. A separate short prefix with a proposition substituted for its proof must be rejected. The two kernels are related implementations. The second version checks the exported probes. The source formalization remains in 4.12.0. The [run record](certificates/RUN.md) also describes the inconclusive Rust attempt.

For a fresh record in a new directory use `--emit /new/directory` with either full mode. This writes new reports for inspection in place of comparing them. Use the default comparison mode for ordinary verification.

## Reading map

| Paper step | Lean files and statements |
|---|---|
| Digit formula, periodicity and shifts | [Trit](lean/FirstTwo/Trit.lean), [Period](lean/FirstTwo/Period.lean), [Shift](lean/FirstTwo/Shift.lean) |
| Row recurrence and bounds | [Rows](lean/FirstTwo/Rows.lean), [Table](lean/FirstTwo/Table.lean), [Three](lean/FirstTwo/Three.lean) |
| Refined offsets and large indices | [Windows](lean/FirstTwo/Windows.lean), [ShortTable](lean/FirstTwo/ShortTable.lean), [First](lean/FirstTwo/First.lean), [Sharp](lean/FirstTwo/Sharp.lean) |
| Prefix reduction and classification | [Weight](lean/FirstTwo/Weight.lean), [Lift](lean/FirstTwo/Lift.lean), [Ordinary](lean/FirstTwo/Ordinary.lean) |
| Sharpness controls | `high`, `equality`, `sharp_late`, `sharp_prefix` and `shortened_modulus` in [Contracts](lean/Contracts.lean) |

## Rebuild the manuscript

The PDF is already included. Rebuilding needs Python with ReportLab, pdfLaTeX and the fonts and packages listed in [style.tex](paper/style.tex). The local run used ReportLab 4.4.9 and TeX Live 2023. The paper build uses a temporary directory and leaves the proof files alone. Rendering bytes can vary across TeX installations.

```sh
python3 -B paper/build.py --output /tmp/first-two-review.pdf
```
