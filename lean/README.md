# Lean formalizations

This directory contains zero-dependency Lean 4.35.0 formalizations of all top-line unconditional theorems in this repository.

## Verification standard

Every module in `MathFrontier/` must build cleanly with `lake build` under `leanprover/lean4:v4.35.0` and satisfy:
- Zero `sorry`
- Zero `native_decide`
- Standard Lean axioms only (`propext`, `Classical.choice`, `Quot.sound`), checked via `#print axioms` at the end of every module.

## Building & auditing

```sh
cd lean
lake build
```

See [`formalization.yaml`](formalization.yaml) and [`docs/`](docs/) for per-family scope notes and theorem tables, and [`Challenges/`](Challenges/README.md) for open North-Star challenge specifications.
