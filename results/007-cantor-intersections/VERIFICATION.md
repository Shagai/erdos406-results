# Verification guide

Run these commands from the top of the `007-cantor-intersections` folder. The audited configuration uses Python 3.14.6, Lean 4.12.0, Lake 5.0.0 and Git. Verification uses the Python standard library and requires Python 3.10 or newer. Compiling the PDF is separate.

## 1. Check the sealed inputs and finite calculations

```sh
python3 -IB verify.py --quick
```

This checks [SHA256SUMS](SHA256SUMS), compares the recorded versions with the pins and recomputes the finite certificates. It does no Lean compilation. A SHA-256 manifest detects changes relative to a trusted copy. The package carries no signature.

## 2. Run the complete proof

Use [lean/lean-toolchain](lean/lean-toolchain) with Elan or provide the matching `lean` and `lake` binaries on your path. Lean must report Git hash `dc2533473114eb8656439ff2b9335209784aa640`. Keep [the manifest](lean/lake-manifest.json) unchanged and start with an ordinary shell without a custom `LEAN_PATH`.

```sh
(cd lean && lake build Cantor)
python3 -IBu verify.py
```

The first command prepares dependencies and may fetch them on a new machine. Once they are present the second command can run directly. The default verifier checks all eight dependency checkouts for the pinned revision and tracked edits. It gets their library paths from Lake and excludes the project's existing build directory. A checkout check does not authenticate cached objects.

The verifier compiles every project module in import order in a new temporary directory. It uses `lean -s 65536 -t0 -j2 -DwarningAsError=true`. It also compiles the [statement client](lean/Contracts.lean) and the [audit driver](lean/Audit.lean), which are outside the ordinary `Cantor` library target. It compares all three generated reports to the archived files and repeats the arithmetic checks. A successful normal run ends with `PASS cold audit matches 3 distributed reports`.

### Rebuilding dependencies from source

For the primary path use the eight pinned checkouts in `lean/.lake/packages` with ProofWidgets JavaScript resources prepared under `proofwidgets/.lake/build/js`. Alternatively supply the parent of the eight checkouts with `--packages`. Keep the output outside this package.

```sh
work=$(mktemp -d)
python3 -IBu checks/source.py "$work/deps"
python3 -IBu verify.py --deps "$work/deps/.lake/build/lib"
```

[checks/source.py](checks/source.py) reads each Git revision using `git archive`, copies the prepared ProofWidgets JavaScript, checks that no Lean objects are present, and builds the transitive closure of 17 direct Mathlib imports in a separate Lake project. It uses a prebuilt compiler and bundled Lean libraries. It does not rebuild the compiler. The [dependency record](certificates/dependencies.json) gives the pins and hashes, and [the build report](certificates/dependency-build.txt) lists the modules.

You can pass another dependency-only search path with `--deps`. In this mode the caller supplies its provenance. Both modes reject dependency paths shadowing the project modules. The eleven bundled modules under `Erdos406Lab/Pressure` are mathematical source files. No second project checkout is required.

### Comparing a different environment

For a diagnostic run, add `--emit "$work/alternate"` to the full verifier with a new output directory. This performs the build, audit, statement controls and arithmetic checks but writes new reports instead of requiring equality with the distributed reports. It can also bootstrap a development tree without a manifest. For a distributed package, first run the normal check and investigate any difference before accepting new records. Do not overwrite the references with the result being tested.

## 3. Read the proof statements

The [paper](paper/cantor-intersections.pdf) and the [illustrated guide](paper/reading-guide.pdf) give two ways into the argument. For the principal applications, start with these four files.

* [Maximum.lean](lean/Maximum.lean) gives one statement with the root equation, universal upper bound and attaining family for two through six distinct slopes.
* [Readback.lean](lean/Readback.lean) specializes the results to ordinary digits, explicit examples and residue classes.
* [Strict.lean](lean/Strict.lean) combines [the depth-39 spacing](lean/SpacingResult.lean) with [the joint depth-42 obstruction](lean/Boundary.lean) to prove separation and a one-per-window bound for every nonzero 3-adic multiplier. Its `digits` theorem specializes to ordinary powers of two.
* [CombinedBound.lean](lean/CombinedBound.lean) uses the weaker distance $D=158750992638$ in the explicit minimum. The sharper ceiling for $D+486$ follows on paper by partitioning into blocks using `Strict.interval`. No claim of a second start follows.

The independently stated client is [lean/Contracts.lean](lean/Contracts.lean). All statements in that file are in namespace `VIIProbes`. Useful starting points follow.

| Question | Definition or proof |
| --- | --- |
| What is a digit? | [Digits](lean/Cantor/Digits.lean) reduces an element of Mathlib's `ℤ_[3]` modulo $3^{i+1}$ and divides its representative by $3^i$. [Powers](lean/Cantor/Powers.lean) bridges the resulting predicate to `Nat.digits`. |
| Are the slopes genuinely distinct? | [Dimension](lean/Cantor/Dimension.lean) specifies distinctness and the residue class. [Signs](lean/Cantor/Signs.lean) treats complementary rows and opposite slopes. |
| Which prefixes count? | [Upper](lean/Cantor/Upper.lean) counts residue classes with an actual witness, both at the root and under any fixed prefix. |
| Which dimensions are used? | [Covers](lean/Cantor/Covers.lean) proves a lower bound for Mathlib's `dimH`. [Spectra](lean/Cantor/Spectra.lean) defines upper box and Assouad dimension by cylinder counts, and packing dimension by countable covers using upper box dimension. The paper explains the conventional identifications. No equivalence with a separate packing-measure implementation is claimed. |
| Why is the maximum sharp? | [Patterns](lean/Cantor/Patterns.lean), [Distances](lean/Erdos406Lab/Pressure/Distances.lean), [Sharp](lean/Erdos406Lab/Pressure/Sharp.lean) and [Attainment](lean/Cantor/Attainment.lean) bound all trees and construct examples realizing the rate. |
| Where does the strict drop come from? | [Saving](lean/Cantor/Saving.lean) treats unequal levels away from the ratio three. [Residual](lean/Cantor/Residual.lean), [Rows](lean/Cantor/Rows.lean), [Charge](lean/Cantor/Charge.lean) and [Combined](lean/Cantor/Combined.lean) cover the delayed prediction. [Orientation](lean/Cantor/Orientation.lean) handles both orders. [FourthLevel](lean/Cantor/FourthLevel.lean) uses a carry-free relation for the four homogeneous rows. |
| What is uniform? | [AllStarts](lean/Cantor/AllStarts.lean) uses natural digits. [Orbit](lean/Cantor/Orbit.lean) quantifies the constant before the nonzero multiplier and the interval. The shifts come before the constant for the strict three-time saving. The later residue estimates allow shifts of any size. |
| Where is the smaller exponent proved? | [Blocks](lean/Cantor/Blocks.lean), [Recurrence](lean/Cantor/Recurrence.lean), [Component](lean/Cantor/Component.lean) and [Special](lean/Cantor/Special.lean) prove the forced block, recurrence, dimension and count for the specific shifts $2,8$. |
| How are repeated levels treated? | [Paired](lean/Cantor/Paired.lean) proves a conditional exclusion across an input fork. [FourWeights](lean/Cantor/FourWeights.lean) and [FourSteps](lean/Cantor/FourSteps.lean) check each endpoint case and the full product. [Consecutive](lean/Cantor/Consecutive.lean) treats equal delays. [FourSharp](lean/Cantor/FourSharp.lean) assembles the four-form theorem. |
| Why do five and six work? | [Repeated](lean/Cantor/Repeated.lean) finds two pairs at a common level. [ExtraCost](lean/Cantor/ExtraCost.lean), [Correlations](lean/Cantor/Correlations.lean) and [Padded](lean/Cantor/Padded.lean) prove the local sum and total weight. [ThreeDistances](lean/Cantor/ThreeDistances.lean) bounds the count. [SixSharp](lean/Cantor/SixSharp.lean) finishes the dimension statements. |
| Where is the explicit constant? | [Normalization](lean/Cantor/Normalization.lean) bounds the ratio of endpoint weights. [Explicit](lean/Cantor/Explicit.lean) gives $2^M$ for two through six forms. [Residues](lean/Cantor/Residues.lean) bounds the common levels of chosen shifts. |
| How does the result reach the original digits? | [Prescribed](lean/Cantor/Prescribed.lean) treats prescribed shifts and arbitrary sets of times. [Corners](lean/Cantor/Corners.lean) and [Packing](lean/Cantor/Packing.lean) prove the residue inequality. [Refined](lean/Cantor/Refined.lean) counts within each start class. The clients separatedPowers and sixResidues restate the consequences with natural digits. |

## 4. Interpret the audit

The source scan checks the import graph and flags prohibited constructs in proof sources, including `sorry`, `admit`, explicit axioms and `native_decide`. It is a preliminary check. The proof evidence comes from compilation, inspection and replay.

1. The driver enumerates the declarations of every local proof and client module. It verifies module ownership, names, kinds, level parameters, exact types and definition or theorem bodies as applicable. The audit program itself is executable inspection code. It is never an input to a mathematical proof.
2. For every safe project declaration the driver runs Lean's `collectAxioms`. Only `propext`, `Classical.choice` and `Quot.sound` are allowed. Individual declarations may use a subset. Separately, it checks 449 selected paths from external statements to mathematical dependencies. A dependency check shows reachability, not indispensability.
3. A second traversal follows constants in expressions, theorem proofs, opaque and definition bodies, inductive families, constructors and recursor rules. It rejects any unsafe or partial declaration or disallowed axiom reached by a proof. The closure must have exactly the three standard axioms and the four quotient primitives. The three quotient operations generated by the primitive declaration are regenerated by the kernel.
4. `Environment.replay` reconstructs the closure in an empty environment with trust level zero. The driver then compares the reconstructed constants against the input declarations. The [audit](certificates/audit.txt) records all roots, compiler helpers, paths and totals. This is replay in the same Lean implementation. A separately implemented kernel was not used.
5. The verifier checks [96 printed axiom reports](certificates/printed-axioms.txt). Each of the [117 type changes](certificates/controls.json) has an unchanged positive control. The altered applications must fail with exactly one type mismatch on each designated line. Rejection establishes that the particular term fails at the new type. It does not prove the negation of that type. There are also five kernel calculations testing the gap checker and recurrence. The controls outside `Contracts.lean` are in [clients.py](checks/clients.py).

## 5. Understand the finite checks

* [finite.py](checks/finite.py) builds small independent sets directly, exhausts normalized affine triples modulo 81, checks the fork restriction with the untested terminal positions left free, and tests powers over nine periods.
* [saving.py](checks/saving.py) enumerates signed digits and the larger Boolean set of cases, compares the integer weights by rational arithmetic, and checks the two numerical inequalities for the cut at $n=125d$.
* [component.py](checks/component.py) builds the multiplication automaton from scratch, prunes dead ends, matches labelled transitions to a six-state countdown, verifies the recurrence through depth 96 and checks full residue periods on five orbits. This tests **extendible prefixes**. It does not certify that the power itself extends along that path.
* [paired.py](checks/paired.py) enumerates the endpoint inequalities and causal costs by rational arithmetic. It tests zero-padding when lags coincide, the counterexample to an unconditional exclusion, the four displayed families for $J=4,5,6$ including both quadruples, and the decimal enclosures.
* [residues.py](checks/residues.py) constructs the surviving residues by multiplication modulo a power of three. It checks every nonempty subset at depths $m=0$ through $4$ against every compatible translation, as well as tests with larger shifts and nonunit inputs. The large interval example is verified arithmetically without enumerating that interval.
* [threshold.py](checks/threshold.py) and [envelope.py](checks/envelope.py) implement §18 twice. One memoizes a recursion at the cheapest admissible price for each small child. The other works bottom-up and tries all prices. Both use exact comparisons. They certify the numerical calculation after the entropy reduction. **Theorem D remains a written argument.** No other theorem relies on it.
* [generate.py](checks/generate.py) regenerates [SpacingTable.lean](lean/SpacingTable.lean) and [the lifting history](certificates/lifts.json) from half-exponents. [independent.py](checks/independent.py) enumerates spaced supports and solves for each time residue separately. Both recover the same ordered list and minimum gap.
* [product_check.py](checks/product_check.py) extends trits directly and compares the projected sets with the list and the [five printed rows](paper/paper.tex). It also tests both minimizing pairs together and records the last three branches in [products.json](certificates/products.json). The proof in Lean has its own reduction.

## 6. Rebuild the paper

The paper uses ReportLab for the figures and page furniture, pdfLaTeX with `newpxtext`, `newpxmath`, `inconsolata` and the packages listed in [style.tex](paper/style.tex) for the mathematical typesetting. The checked build used ReportLab 4.4.9. A different font or TeX version can change PDF bytes.

```sh
out=$(mktemp -d)
python3 -B paper/build.py --output "$out/cantor-intersections.pdf"
```

The build runs pdfLaTeX twice with shell escape disabled and uses a temporary working directory. To keep the sealed inputs intact, compare a separate output before replacing any distributed file.

To rebuild the three-page guide, run `python3 -B paper/reading_guide.py "$out/reading-guide.pdf"` with ReportLab and the Arial and Georgia fonts in the macOS Supplemental fonts directory. The guide checks its numerical examples against the certificates. Neither PDF builder is required for proof replay.
