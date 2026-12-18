# Research and verification disclosure

Jorge Camarero Vera provided research direction and supervision. No claim is made that he personally proved, checked or independently reproduced the mathematical or computational work.

OpenAI Codex developed the arguments, wrote and revised the paper and code, and carried out the local checks. Codex using GPT-6 prepared this package, extended the mathematics, formalized the results identified in the verification guide, reconstructed potential failure cases, checked references and ran the builds and audits. The work draws on earlier AI-assisted research within the same project, including the counting argument for distance restrictions and preliminary approaches to the strict saving and large-family result. A complete model-by-model record for the earlier work is unavailable.

Lean 4.12.0 checks the stated formal results against the pinned dependencies. Separate Python checks use integer or rational arithmetic. Theorem D has a written proof and finite numerical checks. Its mathematical reduction remains outside Lean. Internal adversarial checks and multiple implementations are products of the same project. External peer review and independent human verification are unclaimed.

## Short disclosure

OpenAI Codex (GPT-6 for this package, with earlier AI-assisted work whose model versions are incompletely recorded) developed the proofs, wrote the paper and code, and ran the Lean builds, axiom audits and numerical checks. Jorge Camarero Vera provided research direction and supervision only. No personal verification by him is claimed. Theorem D has a written proof with separate finite checks.
