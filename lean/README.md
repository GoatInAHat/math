# Lean formalizations

Zero-dependency Lean 4.35.0 formalizations (no Mathlib). Every module builds with `lake build` under `leanprover/lean4:v4.35.0` and satisfies:
- Zero `sorry` and zero `native_decide`
- Standard Lean axioms only (`propext`, `Classical.choice`, `Quot.sound`), audited via `#print axioms`

## Structure
- `MathFrontier/InfiniteGraphTensors.lean` — Main preprint theorems (Family 001). See [`docs/001.md`](docs/001.md).
- `MathFrontier/Notes/` — Verified working notes (partial icosahedron $\mathrm{CAT}(0)$ bound `2097/100 < 21`, polarized quadratic contradiction helper, and alternative $C_7$ Ptolemy certificate). See [`../notes/README.md`](../notes/README.md).

```sh
cd lean && lake build
```
