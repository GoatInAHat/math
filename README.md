# math

This repository contains mathematical preprints, Lean 4 formalizations, and reproducible exact-arithmetic verification code developed by Bennett Vernon in collaboration with frontier reasoning models (Gemini 4 Neon, GPT 6.3 Astra, and Claude Fable 5.2).

We publish only results checked against unforgiving external verifiers (zero-dependency Lean 4.35.0 with zero `sorry`, zero `native_decide`, and standard axioms only) and clearly separate finished preprints from working notes and partial progress. We defer to the mathematics community on matters of credit, precedence, and concurrent work.

## Navigating the collection

- **Preprints ([manuscript map](CONTENTS.md)):** Currently **1 result family** (100% of unconditional metric theorems formalized in Lean 4.35.0), proving exact Zhou-copositive bounds for three infinite non-bipartite graph families (Möbius ladders $M_{4k}$, odd prisms $C_{2k+1}\square K_2$, bridge-glued $K_{2k}^-$ spindles) and sparse $4$-regular circulants $C_9(1,2)$ and $C_8(1,2)$, resolving Wang–Cao–Li–Gao Conjecture 39 (arXiv:2611.37796v1) at unit weights for both infinite cubic families.
- **Working notes ([notes/README.md](notes/README.md)):** Verified partial progress on the icosahedron $\mathrm{CAT}(0)$ gap ($20.25 \le U_{\mathrm{CAT}} < 20.46 < 21$) and alternative odd-cycle Ptolemy certificates.
- **Lean library ([lean/README.md](lean/README.md)):** Zero-dependency Lean 4.35.0 formalizations and [formalization catalogue](lean/formalization.yaml).
- **Auxiliary checkers:** Pure-stdlib Python verifiers and LP exploration scripts in [`experiments/`](experiments/).
- **Release log:** Chronological updates, cleanups, and revisions in [`history.md`](history.md).
