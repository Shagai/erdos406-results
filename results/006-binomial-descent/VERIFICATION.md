# Reproducing the proof

Run the commands from the root of `006-binomial-descent`. Use UTF-8, Git, Python 3.10 or later and the pinned Lean 4.12.0 release. The verifier uses the Python standard library. The paper has separate build requirements.

## 1. Check files and arithmetic

```sh
python3 -IB verify.py --quick
```

This verifies [SHA256SUMS](SHA256SUMS), checks the recorded compiler and dependency pins, repeats the signed-carry calculation, compares all certificates and examples, and regenerates the Lean table and CSV index. It does **no Lean compilation**. SHA-256 detects changes relative to a trusted digest. An archive carrying its own manifest has no independent signature.

## 2. Run the complete proof

The toolchain is pinned by [lean-toolchain](lean/lean-toolchain) and the exact compiler hash is `dc2533473114eb8656439ff2b9335209784aa640`. Use Elan or put the matching `lean` and `lake` on your path. Keep the [Lake manifest](lean/lake-manifest.json) unchanged.

```sh
(cd lean && lake build BinomialDescent)
python3 -IBu verify.py
```

The first command may fetch dependencies on a new machine. It builds the mathematical library. The second command also checks the external statements and audit driver, and can be used directly once dependencies are available. It verifies the eight dependency Git revisions, checks for tracked edits, and removes the local project's build directory from the search path. A matching checkout alone cannot authenticate a prebuilt dependency object.

The full run starts with an empty directory for package objects. It compiles the project files in import order with `lean -t0 -j2 -DwarningAsError=true`. It refuses an external path already containing `BinomialDescent` or `Contracts`. It compares the new audit, printed reports and control results with the supplied files and repeats the arithmetic checks. A healthy run exits with code zero and ends with `PASS cold audit matches 3 distributed reports`.

### Optional fresh source build of dependencies

For the path used in the primary check, first provide the eight pinned Git checkouts under `lean/.lake/packages`. ProofWidgets needs its prepared JavaScript files under `proofwidgets/.lake/build/js`. A completed Lake preparation supplies these resources. An alternative package directory may be given to `checks/source.py` with `--packages`.

```sh
work=$(mktemp -d)
python3 -IBu checks/source.py "$work/deps"
python3 -IBu verify.py --deps "$work/deps/.lake/build/lib"
```

The script uses `git archive` on the pinned commits, copies the ProofWidgets JavaScript resources and rejects existing Lean objects. It builds a temporary Lake project containing the closure of the four direct Mathlib imports. No dependency checkout is edited. Only the imported parts of the libraries are built. The Lean compiler and bundled libraries are prebuilt. The output directory must be new and outside the package.

With `--deps` the caller supplies an external dependency-only search path and is responsible for its provenance. [dependencies.json](certificates/dependencies.json) records the inputs used here. A full run without `--emit` always compares against the distributed evidence.

### Regenerate the three audit files separately

```sh
work=$(mktemp -d)
python3 -IBu verify.py --emit "$work/reports"
for f in audit.txt printed-axioms.txt controls.json
do
  cmp "certificates/$f" "$work/reports/$f" || exit 1
done
```

The output directory must be new. The `--emit` option is for maintainers and can bootstrap a missing manifest. When a manifest is present, its checks still apply. Emitting files by itself makes no comparison to previous audit results. The verifier sorts declaration lines and the two unordered inventories before comparison.

## 3. Inspect the mathematical statements

[Contracts.lean](lean/Contracts.lean) imports the local library. The following are separate Lean declarations with explicit hypotheses. They check the public statement types against the proof. They are not independent derivations.

| `VIProbes` theorem | What to inspect |
|---|---|
| `digits` | The ordinary list predicate `Nat.digits 3 N ⊆ [0, 1]` agrees with the quotient test for every position, including for zero. |
| `selection` | For a clean total and an index at most that total, selection is equivalent to nondivisibility by three. `Picks.mod_three` also proves the residue is one. |
| `valuation`, `levels` | Exact valuation identity for positive indices including the right endpoint, and the equivalent divisibility test for every level. |
| `coverage` | All 8,192 numerators, all total and selected values, both clean quotients and the odd-divisor alternative. |
| `descent` | For a clean power with exponent at least 8, a qualifying interior coefficient gives a clean predecessor at distance 2 or 8. No minimality hypothesis. |
| `small` | Every clean power beyond exponent 8 has exponent greater than 16. |
| `binary`, `divisible`, `grid` | For the **least** new exponent, vanishing in the first fourteen valuation levels, on multiples of the step size, and at the 16,383 explicit indices. |
| `expansion`, `subsum` | Existence of a finite support and the exclusion for every nonempty proper subset of every such support. |

The variable `n` is an exponent. The variable `N` is a total. The theorem on the grid includes the hypotheses `8 < n`, cleanliness of `2^n` and exclusion of clean powers at every intermediate exponent. The small-case proof ensures ordinary subtraction at `n-14`. The [Formal Conjectures statement](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/406.lean) asks for finiteness of a set of values. This package uses its ordinary digit predicate and proves the narrower statements above. It imports no conjecture or solution assumption.

## 4. Inspect the exhaustive computation

[Table.lean](lean/BinomialDescent/Table.lean) contains the actual certificates. Each of 256 consecutive proofs calls `run_sound` for 32 records. The kernel reduces the Boolean computation by `decide`. The final 255 joins cover the half-open interval $[1,8193)$. The symmetry argument handles the other half. No native evaluator or Python result supplies a proof step.

The [CSV index](certificates/records.csv) locates each record by its 1-based table line and batch start. The column `states` counts entries in the forward or backward list, or live pairs plus dead states in a block. The twelve block rows give positive examples $U,A$ with $16384A=mU$. An empty odd-divisor column means that the certificate uses another conclusion.

- [generate.py](checks/generate.py) constructs the Lean table. [table.py](checks/table.py) parses it, compares each state list, live remainder and dead set, checks interval boundaries and joins, rejects six malformed records and only then regenerates the table.
- [independent.py](checks/independent.py) reduces the fraction $m/Q$ to $a/q$. Write the total as $U=A+B$ with disjoint occupied ternary positions. The equation is $(q-a)A-aB=0$. The signed carry starts at zero. The three digit options change it to $(c+b)/3$ for $b$ equal to $0$, $q-a$ or $-a$, when integral. The conversion to the paper's state is $z=m+2\gcd(m,Q)c$. The checker uses reverse edges and long division and also computes 4,083 binomial coefficients directly.
- [examples.py](checks/examples.py) checks the examples, endpoint coefficients and short exponents. [records.py](checks/records.py) checks all twelve positive selections by ordinary arithmetic and produces the CSV index.

### Direct search through 27 digits

[finite.py](checks/finite.py) uses no graph or generator code. It reads the candidate index only after enumeration. A total $U$ is formed from distinct powers of three. Each position is empty, skipped or selected. The arithmetic check first compares the method below with direct enumeration of all $3^8=6561$ short words.

For a reduced fraction $a/q=m/16384$, split the total and selection as $U=u+Bv$ and $A=x+By$ with $B=3^{13}$. The lower positions have width 13 and the upper positions have width 14. The denominator $q$ is a power of two, so every lower total $u$ determines exactly one possible $x$ in $[0,B)$ by $qx\equiv au\pmod B$. Reject it unless its occupied positions are a subset of those of $u$.

Set $k=(qx-au)/B$. The upper equation becomes $qy=av-k$. Since $a$ is odd, all possible upper totals $v$ occur in a single residue class modulo $q$. Enumerate the clean totals in that class and check whether $y$ selects a subset of their positions. The two halves give every selection exactly once, including those with leading zeros.

For every numerator, the program also tests the unique zero pair. It counts the remaining pairs, compares each minimum positive example to the supplied index and checks the corresponding quotients. [finite.json](certificates/finite.json) records the results. The width 27 includes the longest positive example in the table. Only the Lean induction justifies arbitrary length.

The arithmetic checks share inputs and mathematical ideas. They are additional tests. The unbounded digit-length argument comes from induction in [Core.lean](lean/BinomialDescent/Core.lean) and [Certificate.lean](lean/BinomialDescent/Certificate.lean).

## 5. Understand the audit

[Audit.lean](lean/Audit.lean) enumerates the constants owned by each proof module and the contracts. It checks metadata and inventories the compiler-generated execution helpers separately. All logical roots receive `Lean.collectAxioms` checks. An additional traversal follows types, proof values, opaque bodies, projections, recursor equations and inductives. It rejects any reachable partial or unsafe code and any axiom outside `propext`, `Classical.choice` and `Quot.sound`.

The traversal checks named proof dependencies and follows `coverage`, `descent`, `grid` and `subsum` separately to **each of the 256 batches**. The audit then uses `Lean.Environment.replay` starting from `mkEmptyEnvironment 0`. Lean creates the quotient primitives together. The driver compares reloaded types, levels, kinds and bodies wherever present. Trust level zero requests kernel checking. It still relies on the selected Lean kernel, its primitive rules, the local runtime and the audit program.

The [printed reports](certificates/printed-axioms.txt) give the twelve direct `#print axioms` results. The [negative controls](certificates/controls.json) document twelve matching and altered theorem applications, plus five original and five damaged records evaluated in Lean. A type mismatch establishes that the exact proof does not inhabit the changed statement. It does not disprove the variant.

## 6. Rebuild the paper

Use pdfLaTeX with the packages listed in [style.tex](paper/style.tex) and Python with ReportLab. The tested versions are in [RUN.md](certificates/RUN.md). A temporary folder holds intermediate files.

```sh
python3 -B paper/build.py --output /tmp/binomial-descent.pdf
```

The bundled PDF can be read without TeX or Python. Different fonts, TeX distributions and ReportLab versions can change the PDF bytes.
