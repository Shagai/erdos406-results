# Reproducing Submission III

All commands below start at the package root. Work in a fresh temporary directory. The core proof uses Lean 4.28.0 and Python 3.10 or newer with only the standard library. No Mathlib, C++ compiler, external solver, network or downloaded proof objects are needed once this Lean toolchain is installed. The numerical replays and canonical Mathlib adapter are separate.

## Pick the right check

| Command | Evidence obtained |
|---|---|
| `python3 -IB verify.py quick` | File digests, tree digest and counter transcript |
| `python3 -IB checks/evidence.py` | Internal consistency of the recorded ledger, dependency counts and 136 axiom reports. No Lean compilation |
| `python3 -IB checks/manuscript.py` | Source tables, periods, retained counts and worked examples |
| `python3 -IB verify.py core "$work"` | New build of mathematical lemmas and tests plus 125 axiom reports. This omits the large proof of coverage |
| `python3 -IB verify.py sources "$work"` | Regenerates all 6,707 main proof sources and matches their hashes. This omits compilation |
| `python3 -IB verify.py full "$work" --jobs 4` | Rebuilds the complete kernel proof, then checks contracts, assumptions, dependencies and ledger |
| `python3 -IB verify.py audit "$work"` | Repeats the audit on your own completed full build |
| `python3 -IB verify.py bridge "$work"` | Adds the optional pinned Mathlib formulation to your completed full build |

Set `work=$(mktemp -d)` before **each new** core, sources or full run. Keep the full run's path for audit and bridge. Use an absolute directory outside the package for the work files. None of the tools needs elevated privileges. To replay on another computer install the pinned dependencies there first.

## Direct Lean sources

The [source archive](lean/sources.tar.xz) contains all 6,707 main proof modules in a directory named `Ones56`. To inspect the proof without running a generator, extract it and compare the file digests with the published [index](certificates/sources.sha256).

```sh
out=$(mktemp -d)
tar -xJf lean/sources.tar.xz -C "$out"
cmp certificates/sources.sha256 "$out/Ones56/sources.sha256"
(cd "$out/Ones56" && shasum -a 256 -c sources.sha256)
```

The enclosed README gives a sequential Lean-only build and audit. The parallel procedure below generates exactly the same sources and performs additional checks on the proof dependencies. The optional Mathlib bridge is separate.

## Full proof from source

```sh
python3 -IB verify.py quick
python3 -IB checks/evidence.py
python3 -IB checks/manuscript.py
work=$(mktemp -d)
printf 'Build directory %s\n' "$work"
python3 -IB verify.py full "$work" --jobs 4
```

The large numerical lemmas use `by decide +kernel`. Each closed decision is reduced by Lean's kernel. No native decision procedure, trusted Boolean from a foreign executable, nonstandard axiom or proof placeholder is used. A successful full build concludes with `PASS full kernel proof and audit`.

This is a long build. Choose concurrency to fit available memory. Each running Lean process uses one worker thread in the proof build. The final joins and transitive audits load many modules even with a single job. [Recorded run](certificates/RUN.md) gives machine and timing information. The builder uses `-j1 -s131072 -DwarningAsError=true` and treats unexpected output from proof compilation as a failure.

On interruption, the following command resumes **only your own local build** after matching module sources, inputs, recorded options and object digests.

```sh
python3 -IB verify.py full "$work" --jobs 4 --resume
```

The resumption files are mutable local state. Never use someone else's objects or resume records as evidence of a clean rebuild. The distributed ledger describes the original run. It is not read to satisfy any Lean goal.

## Audits

* [Contract.lean](lean/Contract.lean) imports the final results and checks the types using ordinary division, remainders and list operations. Four altered conclusions or premises must fail with type mismatches. Rejections check statement identity. They do not establish that every altered statement is mathematically false.
* [AuditCore.lean](lean/AuditCore.lean) lists the hand-written mathematical theorems and controls. [Audit.lean](lean/Audit.lean) separately checks the generated coverage root and all four public roots. [AuditBridge.lean](lean/AuditBridge.lean) checks the optional bridge.
* The postprocessor accepts only subsets of `propext`, `Classical.choice` and `Quot.sound`. It requires the expected names and number of reports. A separate negative control injects a spurious dependency into a sample report and requires rejection.
* [Reach.lean](lean/Reach.lean) uses the dependency traversal behind Lean's axiom collector on the kernel environment. It counts the named local checks and joins reachable from the coverage proof. [audit.py](lean/audit.py) compares the totals with the expected tree and checks the module records and source hashes.
* [Tests.lean](lean/Tests.lean) covers positive zero residues, small exceptional powers, a bad period and the preperiod, omitted or changed children, the toy price calculation and a terminal witness. All tests use kernel reductions.

### Additional kernel replay

For the mathematical library, run the toolchain's `leanchecker` from the project root after a core or full build. Use the actual `leanchecker` from the pinned toolchain and an absolute `work` directory.

```sh
LEAN_PATH="$work/lib" leanchecker --fresh -v Ones.Consequences
```

This replays the declarations needed for the mathematics from an empty environment using the same Lean kernel. The large generated numerical lemmas enter later in the import graph. They are verified in the full source build, so this additional command alone cannot certify the final result.

We also used `LEAN_PATH="$work/lib" leanchecker -v OnesRun.Root Ones.Main` to replay the final interval join and the public theorems against their imports. Both checks exited successfully. The [replay transcript](certificates/leanchecker.txt) names the modules. This checks the root declarations against the built modules. Only the first command uses an empty environment.

## Mathlib and canonical digits

This optional check needs a prebuilt [Mathlib checkout](https://github.com/leanprover-community/mathlib4/tree/8f9d9cff6bd728b17a24e163c9402775d9e6a365) at commit `8f9d9cff6bd728b17a24e163c9402775d9e6a365`, on Lean 4.28.0. The imported module is `Mathlib.Data.Nat.Digits.Lemmas`. Supply the absolute paths of Mathlib and its compiled dependencies. For an existing Lake project containing Mathlib under `.lake/packages`, run the following, replacing the example path.

```sh
packages=/absolute/path/to/project/.lake/packages
export MATHLIB_LEAN_PATH=$(python3 -IB -c '
from pathlib import Path
from os import pathsep
import sys
print(pathsep.join(str(p.resolve()) for p in sorted(Path(sys.argv[1]).glob("*/.lake/build/lib/lean"))))' "$packages")
python3 -IB verify.py bridge "$work"
```

The bridge proves equality with `Nat.digits` at its canonical length and equates the pointwise condition with `Nat.digits 3 x ⊆ [0,1]`. Its final theorems give the digit sum, the number of ones and the exact small-weight classification. The bridge uses an already compiled Mathlib. No claim is made that this package rebuilds Mathlib or imports the Formal Conjectures repository.

## Arithmetic replication

These checks use C++17 and Python. The first program also needs a compiler supporting unsigned 128-bit integers. Its control adapter is compiled with the undefined-behavior sanitizer. The separate big-integer reconstruction needs GMP, the GMP C++ interface and pkg-config. Set `CXX` if the compiler command is not `clang++`.

```sh
python3 -IB checks/replay.py --gmp
```

Omit `--gmp` to run only the original implementation and Python controls. Use `--gmp-only` for just the GMP reconstruction. The program compares the two complete sequences of tagged records to the same decompressed tree. [rotations.cpp](checks/rotations.cpp) uses short cyclic words and a price recurrence. [reconstruct.cpp](checks/reconstruct.cpp) uses ordinary modular multiplication with GMP, computes the phase prices directly and iterates even and odd initial residues. The algorithms share the choice of moduli and mathematical filters.

The 4,565 deterministic Python controls check products, powers, digit sums, positive subtraction and phase prices. They also recompute the two reported terminal witnesses. The cap-52 run is a regression control. Only cap 54 enters the 56-ones proof.
