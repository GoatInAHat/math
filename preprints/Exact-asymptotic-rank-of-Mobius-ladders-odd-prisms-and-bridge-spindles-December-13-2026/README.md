# [Exact Zhou-Copositive Metric Bounds for Möbius Ladders, Odd Prisms, Bridge-Glued Spindles, and Sparse Circulants](paper.pdf)

Bennett Vernon · December 13, 2026 edition · [Family 001](../../CONTENTS.md#family-001)

Proves unconditional metric upper bounds under Zhou's quadratic copositive mass constraint $c J - 2d \in \mathcal{COP}_n$—using only triangle inequalities and elementary copositivity tests, with no $\mathrm{CAT}(0)$ curvature assumption—for three infinite non-bipartite graph families (all even Möbius ladders $M_{4k}$, all odd prisms $C_{2k+1}\square K_2$, and all bridge-glued $K_{2k}^-$ spindles, specializing to the Moser spindle at $k=2$) and two sparse $4$-regular circulants ($C_9(1,2)$ at $27/2 > \mathrm{MaxCut}=12$ and $C_8(1,2)$ at $12$).

In particular, $M_{4k}$ and $C_{2k+1}\square K_2$ have cut deficit $W - M = 2$ and lie in the two-deletion near-bipartite class of Wang, Cao, Li, and Gao (arXiv:2611.37796v1), removing the $\frac{1}{W-4}$ slack of their Theorem 26 and resolving their Conjecture 39 at unit weights for both infinite cubic families (conditional on Zhou, arXiv:2610.34273v3).

## Lean formalization

All six unconditional metric theorems are formalized in zero-dependency Lean 4.35.0 over arbitrary linearly ordered fields, with zero `sorry`, zero `native_decide`, and standard axioms only. [Scope and declarations](../../lean/docs/001.md) · [Lean source](../../lean/MathFrontier/InfiniteGraphTensors.lean)

## Auxiliary code

Symmetry-reduced LP search and exact rational certificate tools: [`experiments/graph_tensors/`](../../experiments/graph_tensors/).

## Manuscript files

The [LaTeX source](build/main.tex) builds [`paper.pdf`](paper.pdf) via `tectonic`:

```sh
cd build
tectonic main.tex
cp main.pdf ../paper.pdf
```

## Citation

```bibtex
@misc{Vernon:Infinite-graph-tensor-families-December-13-2026,
  author = {Bennett Vernon},
  title = {{Exact Zhou-Copositive Metric Bounds for M\"obius Ladders, Odd Prisms, Bridge-Glued Spindles, and Sparse Circulants}},
  howpublished = {Preprint, \url{https://github.com/GoatInAHat/math/blob/main/preprints/Exact-asymptotic-rank-of-Mobius-ladders-odd-prisms-and-bridge-spindles-December-13-2026/paper.pdf}},
  year = {2026}
}
```
