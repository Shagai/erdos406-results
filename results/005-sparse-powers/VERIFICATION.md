# Verification guide for Result V

## First pass

From this directory, run the quick check using Python 3.10 or later. It requires only the standard library.

```sh
python3 -B verify.py --quick
```

This checks [SHA256SUMS](SHA256SUMS) and reproduces the numerical certificates. The manifest covers all distributed files except itself. A separately trusted digest or copy is needed to establish authenticity. There is no public signature.

[checks/arithmetic.py](checks/arithmetic.py) checks the small rational constants, the exact sum through group 12, a telescoping tail budget and the failure of the same numerical estimate with exponent nine. It samples 1,024 positive tiers. It tests the carry invariant on 114,814 signed inputs, the run formula on 4,095 clean words for five shifts and the digit and shift counts of $2^n$ for $0\le n\le1024$. Those examples do not establish the infinite series or the optimal exponent.

## Full Lean run

Use Git and [Lean 4.36.0](https://github.com/leanprover/lean4/releases/tag/v4.36.0), commit `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`. The [toolchain](lean/lean-toolchain), [project](lean/lakefile.toml) and [lock file](lean/lake-manifest.json) specify all inputs. The two main dependencies are

* [Matveev](https://github.com/jcobosmeta/lean-matveev-theorem/tree/4ecdc9f1dc6bac40a7f61ca41f620b176704e550) at `4ecdc9f1dc6bac40a7f61ca41f620b176704e550`.
* [Mathlib](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842) at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`.

Keep the manifest unchanged. With Elan or the pinned distribution on `PATH`, a standard setup followed by a fresh package replay is

```sh
(cd lean && lake build Ternary)
python3 -B verify.py
```

The first command can fetch public dependencies and cached build products. A prepared project needs only the second command. For a dependency build from source start with an unused extraction, with no local build products. Use `lake --no-cache build Ternary` in place of the first Lake command. This can require substantial local time and disk space. The local source rebuild is documented in [the run record](certificates/RUN.md).

The verifier checks the ten Git revisions and that no tracked dependency files have changed. These checks alone cannot authenticate precompiled files. For a separately built offline dependency tree, pass its dependency-only search path with `--deps`. The verifier then bypasses Lake, leaving dependency provenance to the caller. It excludes local proof objects from the import path in both modes.

## What is proved

[Contracts.lean](lean/Contracts.lean) spells out the statements using ordinary trits and a separate existential definition of a signed representation. There are 20 theorem probes.

| Mathematical step | Source or probe |
|---|---|
| Ordinary support, counting and series | [Word](lean/Ternary/Word.lean), [Main](lean/Ternary/Main.lean), `positive`, `finite`, `count`, `series`, `cover`, `separated` |
| Choice of minimum over signed representations | [Orbit](lean/Ternary/Signed/Orbit.lean), `minimum_ok` |
| Controlling repeated coefficients and carries | [Balanced](lean/Ternary/Signed/Balanced.lean), [Normalize](lean/Ternary/Signed/Normalize.lean) |
| Cuts, packing and common endpoint | [Local](lean/Ternary/Local.lean), [Blocks](lean/Ternary/Signed/Blocks.lean), [Scales](lean/Ternary/Signed/Scales.lean) |
| Large-gap comparison | [Sizes](lean/Ternary/Sizes.lean), [Prefix](lean/Ternary/Signed/Prefix.lean), [Gap](lean/Ternary/Signed/Gap.lean), [Long](lean/Ternary/Signed/Long.lean) |
| Weighted logarithm and constants | [Forms](lean/Ternary/Forms.lean), [Constants](lean/Ternary/Constants.lean), [Matveev, Theorem 2.2](https://github.com/jcobosmeta/lean-matveev-theorem/blob/4ecdc9f1dc6bac40a7f61ca41f620b176704e550/Matveev/Thm22.lean) |
| Reset, groups and total charge | [Ratios](lean/Ternary/Weighted/Ratios.lean), [Reset](lean/Ternary/Weighted/Reset.lean), [Schedule](lean/Ternary/Weighted/Schedule.lean), [Budget](lean/Ternary/Weighted/Budget.lean) |
| First-success induction and integer translation | [Packing](lean/Ternary/Weighted/Packing.lean), [Moment](lean/Ternary/Weighted/Moment.lean), [Integer](lean/Ternary/Weighted/Integer.lean) |
| Signed series and covers | [Signed.Main](lean/Ternary/Signed/Main.lean), `signed_series`, `signed_count`, `signed_cover`, `signed_width` |
| Limits | [Asymptotic](lean/Ternary/Asymptotic.lean), `asymptotic`, `signed_limit` |
| Shifts and run endpoints | [Changes](lean/Ternary/Changes.lean), [Shifted](lean/Ternary/Shifted.lean), [Runs](lean/Ternary/Runs.lean), `edges`, `shift_series`, `shift_cover`, `variable_shift`, `runs_series`, `runs_count`, `runs_limit` |

The ordinary proof and signed proof share the adaptive argument. The paper deduces the ordinary bound from the signed case. Lean also checks a direct ordinary-digit path. The signed series uses the subtype of represented integers. Its minimum is positive and attained. This avoids using a default value for missing representations in the series.

## Kernel audit

[verify.py](verify.py) rebuilds every local module in a fresh directory with `lean -t0 -j2 -DwarningAsError=true`. It checks imports, source coverage and prohibited proof shortcuts. [Audit.lean](lean/Audit.lean) is the verification driver and is excluded from the logical roots.

The audit checks declaration ownership, collects transitive axioms per local root, and separately traverses types and bodies, including theorem proofs, opaque values, projections, inductive families and recursor rules. Only `propext`, `Classical.choice` and `Quot.sound` are permitted as axioms. Quotient primitives are handled separately. Unresolved terms and unsafe or partial dependencies fail the audit.

The closure is replayed into an empty Lean environment at trust level zero. Names, universe parameters, kinds, types and available bodies must agree. Fifteen specific dependency checks include paths from all three series statements to `Matveev.matveev_thm22`. Its proof is part of the closure. There is no extra unproved logarithm hypothesis.

Each probe gets a separate `#print axioms` report. The verifier requires the original types to compile and 14 altered types to fail specifically by type mismatch. They change the exponent, constants, digit predicate, hypotheses or endpoints. These controls check which statements the proofs certify. A failed reapplication alone says nothing about whether a different theorem can be proved.

## Additional Rust check

To replay the exported proofs with the [Nanoda checker](https://github.com/ammkrn/nanoda_lib) shipped in the pinned distribution, run

```sh
python3 -B verify.py --second-check /path/to/lean-4.36.0
```

The argument is the distribution root containing `bin/leanexport` and `bin/nanoda_bin`. [checks/second.py](checks/second.py) requests all 20 theorem probes by name, checks the compiler metadata, axiom inventory and presence of theorem bodies, and invokes Nanoda 0.4.17 with the three-axiom allowlist. It checks two failure controls on short prefixes, one replacing a proof with its proposition and one disallowing all axioms. It then checks the entire unchanged export. The temporary uncompressed export is about 844 MB. This run needs additional memory and disk space.

The Rust checker uses a different type-checking implementation. It relies on the same source definitions and the export step. The additional run covers the probe closure, while the primary audit covers all local logical roots. The two declaration counts need not agree. The exporter also emits whole inductive families and recursors.

To write new reports for inspection, use `--emit /new/directory` with a full run. This bypasses comparison with the supplied reports. Normal verification performs the comparison instead.

## Paper

The included PDF can be read without any build tools. To typeset a separate copy, use Python with ReportLab, pdfLaTeX and the packages in [style.tex](paper/style.tex). The local run used ReportLab 4.4.9 and TeX Live 2023. PDF bytes can vary between environments.

```sh
python3 -B paper/build.py --output /tmp/sparse-powers-review.pdf
```
