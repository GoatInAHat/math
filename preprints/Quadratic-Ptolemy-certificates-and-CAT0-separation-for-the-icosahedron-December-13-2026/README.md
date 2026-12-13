# [Quadratic Ptolemy certificates and CAT(0) separation for the icosahedron](paper.pdf)

GoatInAHat Math Collective · December 13, 2026 edition · [Quadratic Ptolemy certificates and CAT(0) separation](../../CONTENTS.md#family-003)

Moves one degree above linear metric routing into 4-point Ptolemy / $\mathrm{CAT}(0)$ geometry. Proves unconditionally in pure Lean 4.35.0 (without symmetry assumptions) that on the 12-vertex icosahedron graph, $U_{\mathrm{CAT}}(\mathrm{Icosa}) \le 2097/100 = 20.97 < 21 = U_{\mathrm{CP}}^{\Delta}(\mathrm{Icosa})$, accompanied by exact enumeration confirming $L_3 = 81/4$ and an exact rational local-rigidity certificate ruling out any improvement within $\ell_\infty$-distance $1/1220$ of every optimal $(9,9,9)$ 3-block table. Also provides independent edge-supported quadratic Ptolemy certificates for odd cycles $C_7..C_{15}$ (explicitly crediting Wang, Cao, Li, and Gao, arXiv:2611.37796v1, for prior determination of odd-cycle asymptotic rank) and records an exact Euclidean Fermat–Weber barrier isolating Zhou Problem 8.3 ($\sigma_3$) strictly off the flat face to $2.0698 < S \le 9/4$.

## Lean formalization

Both Lean modules compile in zero-dependency Lean 4.35.0 with zero `sorry`, zero `native_decide`, and standard axioms only. [Scope and declarations](../../lean/docs/003.md) · [Icosahedron module](../../lean/MathFrontier/IcosahedronCAT0.lean) · [Odd-cycle Ptolemy module](../../lean/MathFrontier/OddCyclePtolemy.lean)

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
  author = {{GoatInAHat Math Collective}},
  title = {{Quadratic Ptolemy certificates, CAT(0) separation for the icosahedron, and curvature barriers}},
  howpublished = {Preprint, \url{https://github.com/GoatInAHat/math/blob/main/preprints/Quadratic-Ptolemy-certificates-and-CAT0-separation-for-the-icosahedron-December-13-2026/paper.pdf}},
  year = {2026}
}
```
