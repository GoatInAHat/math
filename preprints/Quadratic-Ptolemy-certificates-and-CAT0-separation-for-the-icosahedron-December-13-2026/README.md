# [Quadratic Ptolemy certificates and CAT(0) separation for the icosahedron](paper.pdf)

Bennett Vernon · December 13, 2026 edition · [Quadratic Ptolemy certificates and CAT(0) separation](../../CONTENTS.md#family-003)

Moves one degree above linear metric routing into 4-point Ptolemy / $\mathrm{CAT}(0)$ geometry. Proves the general **Polarized Quadratic Routing Collapse Theorem** in pure Lean 4.35.0 (`MathFrontier.QuadraticRouting`), proves unconditionally in Lean 4.35.0 that $U_{\mathrm{CAT}}(\mathrm{Icosa}) \le 2097/100 < 21$, and instantiates the polarized quadratic calculus via an exact 2,211-monomial integer certificate proving **$U_{\mathrm{CAT}}(\mathrm{Icosa}) < 1023/50 = 20.46$** (removing 71% of the remaining gap to $L_3 = 81/4$), alongside exact enumeration ($L_3 = 81/4$) and local rigidity within radius $1/1220$. Also provides independent edge-supported quadratic Ptolemy certificates for odd cycles $C_7..C_{15}$ (explicitly crediting Wang, Cao, Li, and Gao, arXiv:2611.37796v1, for prior determination of odd-cycle asymptotic rank) and records an exact Euclidean Fermat–Weber barrier isolating Zhou Problem 8.3 ($\sigma_3$) strictly off the flat face to $2.0698 < S \le 9/4$.

## Lean formalization

Both Lean modules compile in zero-dependency Lean 4.35.0 with zero `sorry`, zero `native_decide`, and standard axioms only. [Scope and declarations](../../lean/docs/003.md) · [Quadratic routing master module](../../lean/MathFrontier/QuadraticRouting.lean) · [Icosahedron module](../../lean/MathFrontier/IcosahedronCAT0.lean) · [Odd-cycle Ptolemy module](../../lean/MathFrontier/OddCyclePtolemy.lean)

## Auxiliary code

Exact icosahedron enumeration & tangent-cone rigidity checker: [`experiments/icosahedron/`](../../experiments/icosahedron/). Odd-cycle integer certificate checker ($C_7..C_{15}$): [`experiments/odd_cycles/`](../../experiments/odd_cycles/).

## Manuscript files

The [LaTeX source](build/main.tex) builds [`paper.pdf`](paper.pdf) via `tectonic`:

```sh
cd build
tectonic main.tex
cp main.pdf ../paper.pdf
```

## Citation

```bibtex
@misc{GHMath:Icosahedron-CAT0-separation-December-13-2026,
  author = {Bennett Vernon},
  title = {{Quadratic Ptolemy certificates, CAT(0) separation for the icosahedron, and curvature barriers}},
  howpublished = {Preprint, \url{https://github.com/GoatInAHat/math/blob/main/preprints/Quadratic-Ptolemy-certificates-and-CAT0-separation-for-the-icosahedron-December-13-2026/paper.pdf}},
  year = {2026}
}
```
