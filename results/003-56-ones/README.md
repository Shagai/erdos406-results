# Submission III · At least 56 ones

**Partial result for Erdős problem 406.** Jorge Camarero Vera directed and supervised the research. The Lean proof includes the exhaustive computation.

[Read the six-page paper](paper/56-ones.pdf) · [Formal statements](lean/Ones/Main.lean) · [Verification guide](VERIFICATION.md) · [Certificate index](certificates/README.md) · [Contributions](AI_DISCLOSURE.md) · [License](LICENSE)

## The claim

For every integer $n>8$, if none of the 19 least significant ternary digits of $2^n$ equals 2, then the sum of **all** its ordinary ternary digits is at least 56. In this statement a 2 above the prefix contributes two. If the entire expansion omits 2, the digit sum counts the ones.

Consequently the only powers of two expressible as sums of at most 55 **distinct** nonnegative powers of three are $1,4,256$, corresponding to $n=0,2,8$. The bound leaves [Erdős problem 406](https://www.erdosproblems.com/406) open. A putative infinite sequence could have growing digit sums.

## Verification result

Lean 4.28.0 accepted the full coverage theorem and all four public results. The [recorded build](certificates/RUN.md) took 12 hours and 39 minutes through the main proof. All 136 axiom reports use only the permitted axioms. The two arithmetic implementations agreed on all 1,034,140 tagged records. For a fast consistency check, run the following from the package root with Python 3.10 or newer.

```sh
python3 -IB verify.py quick
python3 -IB checks/evidence.py
python3 -IB checks/manuscript.py
```

These commands read the recorded evidence. The [full build](VERIFICATION.md) regenerates and checks the proof itself.

## What to review first

1. Start with the theorem and comparison on page 1. Pages 2 and 3 explain the positive representative, the carry argument, and how taking the maximum separately at different rotations improves the bound.
2. Check the lifting factors on page 4, the counts on page 5 and the [worked checks](certificates/manuscript.txt). The numerical minimum of 62 applies only to the last stage under the earlier cutoff of 54.
3. Read the four [public contracts](lean/Contract.lean), then [the optional Mathlib formulation](lean/Bridge.lean). The latter uses the canonical digit list with no leading zeros.
4. Compare the [core audit](certificates/core-axioms.txt), [complete proof audit](certificates/axioms.txt), [Mathlib audit](certificates/bridge-axioms.txt) and [reachable checks](certificates/reachable.txt). [Reproduction instructions](VERIFICATION.md) distinguish quick tests from a full rebuild.

## Where this fits

[Dimitrov and Howe, Theorem 1.2](https://arxiv.org/pdf/2105.06440#page=3) treat at most 25 distinct summands. The classification here extends that cutoff to 55. [Ullberg](https://github.com/hmzakat-byte/erdos-406-research/blob/7be82e763a766700fe0e9aa1a08b0996bc4027d2/updates/2026-12-17/paper/intervals.tex#L241-L303) and [Audric](https://aixiv.online/pdf/2612.05536#page=1) bound the balanced ternary weight of the **exponent** $n$. The present result bounds the ordinary ternary digit sum of the **value** $2^n$. We make no priority claim.

## Package map

| Location | Contents |
|---|---|
| [paper](paper/56-ones.tex) | LaTeX manuscript, PDF and [build notes](paper/README.md) |
| [lean/Ones](lean/Ones) | Arithmetic, general inequalities, traversal rules and statements |
| [lean/batch.py](lean/batch.py), [middle.py](lean/middle.py), [assemble.py](lean/assemble.py) | Deterministic generators for the kernel computations and their composition |
| [checks](checks) | Original four-length search, controls and separate GMP reconstruction |
| [certificates](certificates/README.md) | Compressed survivor tree, SHA-256 index, module ledger and audits |
| [verify.py](verify.py) | Offline verification entry point |
| [SHA256SUMS](SHA256SUMS) | SHA-256 digests of the distributed files |

The [complete Lean source archive](lean/sources.tar.xz) also permits a sequential replay without Python or C++. It contains the same 6,707 proof modules, the statement checks, the final axiom audit and instructions. The [source index](certificates/sources.sha256) pins every proof module. No compiled objects are included.
