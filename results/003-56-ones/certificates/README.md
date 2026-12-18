# Reading the certificate

[Recorded build, timings and results](RUN.md) · [Replay instructions](../VERIFICATION.md)

The computational input is [traversal.txt.gz](traversal.txt.gz). Its decompressed SHA-256 is

```text
9c0d24ff43f71fa9e9286946078395575ad57865b58c1435b3b983c42600188b
```

The first 1,034,140 lines are a depth-first tree. Each line is a letter and a nonnegative decimal representative. Its parent is the most recent representative at the preceding level. The last nine lines are the [numerical summary](../checks/rot54.txt). No validity claim relies on parsing or accepting those nine lines as a proof.

| Tag | Step for the representative | Meaning in the numerical search | Lines |
|---|---|---|---:|
| P | H | Clean 13-trit prefix | 4,096 |
| A | A | Passes length 72 | 91,411 |
| B | B | Passes the individual test at 78 | 100,026 |
| C | B | Also passes the first joint test | 7,514 |
| D | C | Passes the length-54 stage | 188,043 |
| E | D | Passes the 19-trit refinement | 643,050 |

Step letters follow the paper. Tag C repeats the same integer as its B parent. No exponent lift takes place at that edge. The generators check the tree's digest, uniqueness, class ranges and congruences as data hygiene.

## How the certificate becomes a proof

The cover is allowed to be a superset. For each retained child Lean must prove that the child cannot contain a counterexample. For every other lift it must prove a valid exclusion. Neither counts nor file hashes can discharge either obligation.

* The initial `fL` proofs divide the first period into 1,458 intervals of 729 consecutive representatives. They include the odd representatives.
* `fP` and `fA` check the individual tests at 72 and 78. Each `fB` rules out a B tag by the first joint inequality. The other B tags have matching C tags and are resolved directly by `fC`.
* `fC` checks all 1,558 lifts at length 54. Each `fD` checks the 729 extensions at 19 trits. Each `fE` proves that all 757 final lifts are impossible.
* `jD`, `jC`, `jA`, `jP` and `jL` combine these proofs from the leaves upward. The exact child lists are Lean type indices. The last interval join proves `Ones.coverage` with no remaining input premise.

There are 1,028,084 named local checks and 292,522 named node or interval proofs. The latter count omits the final range joins. The post-build utility [Reach.lean](../lean/Reach.lean) traverses the kernel environment to count named checks and joins that actually occur in the dependency graph of `Ones.coverage`.

## Evidence files

| File | What it checks |
|---|---|
| [sources.sha256](sources.sha256) | SHA-256 of the 6,707 Lean modules for the main proof, including the generated files |
| [core-axioms.txt](core-axioms.txt) | 125 reports covering the mathematical lemmas and controls |
| [axioms.txt](axioms.txt) | Axiom reports for the full coverage proof and all four public theorems |
| [bridge-axioms.txt](bridge-axioms.txt) | Separate reports for the optional Mathlib bridge |
| [leanchecker.txt](leanchecker.txt) | Same-kernel replay for the mathematical library and final declarations, with the scope specified in the guide |
| [contracts.txt](contracts.txt) | Exact statement checks and altered-type rejections |
| [reachable.txt](reachable.txt) | Counts taken from the actual dependency graph |
| [ledger.jsonl.gz](ledger.jsonl.gz) | Recorded build, with source and object digests, input digests, toolchain, flags, UTC intervals and duration for each module |
| [manuscript.txt](manuscript.txt) | Periods, table entries and worked examples in the TeX source |
| [arithmetic.txt](arithmetic.txt) | Numerical replays and comparison of the two survivor trees |

The ledger's object hashes and timestamps describe one local run. A rebuild on a different machine should match the sources, logical conclusions, reported dependencies and transcripts. It need not reproduce compiler objects byte for byte. No compiled Lean objects are supplied.
