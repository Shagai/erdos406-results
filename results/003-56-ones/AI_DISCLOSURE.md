# Contributions and review status

**Jorge Camarero Vera** directed and supervised the research. No personal verification of the argument, source code, numerical replay or Lean proof is claimed.

**AI assistance.** Earlier AI research sessions developed the cyclic-weight argument, the modular searches and the original test programs. Their individual model and version identifiers are incomplete. OpenAI Codex, GPT-6 family, prepared this standalone package. It wrote the present Lean formalization, generated the local proof terms, developed the additional GMP implementation, ran the checks, compared the cited results and drafted the manuscript and these notes.

**Verification boundary.** The Lean kernel checks a mathematical statement about natural numbers and the finite computations in the generated proofs. The axiom reports concern logical dependencies. The separate C++ and GMP implementations and Python controls cross-check numerical data. They share the mathematical sieve, and their agreement is not independent human review. No theorem here establishes the behavior of compiled C++ on arbitrary inputs.

**Review status at release.** Verification was local. There was no external verdict on this result at release. The earlier reviews concern other results. We make no priority claim.
