# Contributions and verification

**Research direction and supervision** · Jorge Camarero Vera

Jorge Camarero Vera directed the research programme, set its objectives and supervised the work. The credit in this package is limited to those roles. No personal proof verification, code authorship or independent recomputation by Jorge is claimed.

**Mathematical work** · AI research agents

Agents developed the reductions, explored bounds, implemented searches and challenged proposed arguments. The count-only comparison draws on P. Ullberg's common-prefix method. His interval manuscript credits the AI assistants Mika and Nyx. Prior work and scope are identified in Section 6 of the paper.

**Preparation of this repository** · OpenAI Codex, GPT-6 family

Codex prepared the standalone C++ and Python implementations, replayed the searches locally, checked the witnesses, prepared the diagram, and drafted and typeset the manuscript and technical documentation. It used existing project findings, code and check records. The exact model version for every earlier agent and the precise build for each part of the work are not established. Models from the earlier asymptotic counting release should not be inferred for this calculation.

**Strength and limitations of the checks**

- The programs traverse the same finite problem in two coordinate systems. They use different representations, initialization and arithmetic. They share a mathematical reduction, digit test, interval convention, compiler family and hardware in the local replay.
- The two implementations in this release were prepared with knowledge of the same earlier results. Their agreement is a cross-check. It does not constitute a blinded replication by separate human teams.
- The Python replay inverts the coordinates, checks the full terminal sets, recomputes all retained lists and carries out the remaining lifts. A short separate script checks the ordinary examples directly.
- This is a computer-assisted finite proof. The paper describes the computational checks available when it was submitted. The later Lean supplement is described below. The separate Lean counting theorem in the earlier repository is not a dependency.
- No external peer review, independent human sign-off, hosted build or resolution of Erdős Problem 406 is claimed.

**Second draft** · Codex implemented the ancestor-count test, verified the revised manuscript against the data, and wrote the additional Rust and Python checks. The author of these checks had seen the original argument and its outputs. Both search directions rely on the same finite-width reduction. The new checks give no independent human sign-off.

**Lean supplement** · OpenAI Codex (GPT-6 family) wrote the Lean definitions and proofs, generated the proof modules and certificate tables, ran the checks, and prepared the verification notes. Jorge Camarero Vera directed and supervised this work. No personal verification by Jorge or independent human review is claimed.

Lean’s kernel checked the [joint proof](lean/kernel/VerifiedShort.lean) for the 50,001, 50,002, 250,001 and 250,002 windows. For the longest windows the [combined proof](lean/evidence/long-prefix-audit.txt) still has an explicit hypothesis for 78 of the 81 long roots. The compiled Lean program also passed both full traversals in multiplier coordinates. These runs rely on compilation and execution. The [audit and evidence guide](lean/README.md) distinguishes those runs from the kernel proofs. The supplement was developed with access to the manuscript, code and original data.
