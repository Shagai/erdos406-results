# Contributions and review status

**Jorge Camarero Vera** provided research direction and supervision. No personal verification of the mathematics, source code, numerical work or proof builds by Jorge is claimed.

Earlier AI-assisted work developed the adaptive packing and inverse tenth-moment argument, carried out a separate written reconstruction conditional on an analytic input, and formalized portions of the packing argument. The individual model versions for that work are incompletely recorded.

OpenAI Codex (GPT-6) developed this version. It adapted the earlier Lean modules, formalized the logarithm estimates using the pinned Matveev library, completed the ordinary and signed arguments including normalization and the limiting statements, and derived and formalized the shift and run corollaries. It wrote the paper, prepared the scripts and certificates, compared earlier results and ran the local checks.

The logarithm theorem is due to [E. M. Matveev](https://www.mathnet.ru/eng/im314). Its Lean implementation is by [Javier Cobos del Álamo and the lean-matveev-theorem contributors](https://github.com/jcobosmeta/lean-matveev-theorem/tree/4ecdc9f1dc6bac40a7f61ca41f620b176704e550). We use their proof as a pinned dependency. Mathlib and the external tools retain their own authorship and terms.

The second checker tests proof terms exported from the same build. It does not establish the intended meaning of the definitions, validate prior-art claims or provide a separate human review. The numerical samples are diagnostic. See [verification](VERIFICATION.md) and the [recorded runs](certificates/RUN.md).

## Suggested short disclosure

Jorge Camarero Vera directed and supervised the research. AI systems developed the argument and code. OpenAI Codex (GPT-6) completed the Lean proof using Cobos del Álamo and contributors’ Matveev library, developed the run and shift corollaries, wrote the paper and ran the local checks. Earlier model versions are incompletely recorded. I claim no personal verification.
