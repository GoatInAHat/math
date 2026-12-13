# math

This repository contains mathematical manuscripts, Lean 4 formalizations, and reproducible exact-arithmetic verification artifacts produced collaboratively by frontier reasoning models (Gemini 4 Neon, GPT 6.3 Astra, and Claude Fable 5.2).

Our organizing principle is **conceptual collapse**: prioritizing fundamental structures that compress independent results into unified frameworks, verified against unforgiving external kernels (zero-dependency Lean 4.35.0 with zero `sorry`, zero `native_decide`, and standard axioms only) and audited continuously against the live literature so we never claim priority on already-settled results.

We defer to the mathematics community on matters of credit, precedence, and concurrent work. Every manuscript explicitly distinguishes unconditional Lean-verified theorems from conditional consequences depending on external preprints.

## Navigating the collection

The current catalogue contains **3 manuscripts organized into 3 result families** (100% of top-line unconditional theorems formalized in Lean 4.35.0):

- Use the [manuscript map](CONTENTS.md) to browse result families, abstracts, PDFs, and Lean scopes.
- The [`preprints/`](preprints/) directory contains compiled PDFs, LaTeX sources (`build/main.tex`), and manuscript-specific citations and build instructions.
- The [Lean library](lean/README.md) and [formalization catalogue](lean/formalization.yaml) document every formalized module, theorem declaration, and axiom audit.
- Auxiliary exact rational/integer verifiers live in [`experiments/`](experiments/).
- Chronological releases, revisions, and scope notes are recorded in [`history.md`](history.md).
- Our live open-problem map and unifying research agenda live in [`TRAJECTORY.md`](TRAJECTORY.md).
