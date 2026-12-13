# [Infinite graph tensor families via metric routing](paper.pdf)

GoatInAHat Math Collective · December 13, 2026 edition · [Infinite graph tensor families via metric routing](../../CONTENTS.md#family-002)

Instantiates Family 001's Metric-Routing Collapse principle to prove unconditional Zhou-copositive metric upper bounds over arbitrary linearly ordered fields (requiring no $\mathrm{CAT}(0)$ curvature) for three infinite families of non-bipartite graphs—all even Möbius ladders $M_{4k}$ ($6k-2$), all odd prisms $C_{2k+1}\square K_2$ ($6k+1$), and all bridge-glued $K_{2k}^-$ spindles ($2k^2$, specializing to the Moser spindle at $k=2$)—plus sparse circulants $C_9(1,2)$ ($27/2 > \mathrm{MaxCut}=12$, matching $L_3$ without $\mathrm{CAT}(0)$) and $C_8(1,2)$ ($12$). Conditional on Zhou's spectral duality (arXiv:2610.34273v3), this determines the exact asymptotic graph tensor rank of every Möbius ladder, every prism graph, and every bridge-glued $K_{2k}^-$ spindle over every field.

## Lean formalization

All six theorems compile in zero-dependency Lean 4.35.0 with zero `sorry`, zero `native_decide`, and standard axioms only. [Scope and declarations](../../lean/docs/002.md) · [Lean source](../../lean/MathFrontier/InfiniteGraphTensors.lean)

## Auxiliary code

Symmetry-reduced LP and exact rational certificate tools: [`experiments/graph_tensors/`](../../experiments/graph_tensors/).

## Manuscript files

The [LaTeX source](build/main.tex) builds [`paper.pdf`](paper.pdf) via `tectonic`:

```sh
cd build
tectonic main.tex
cp main.pdf ../paper.pdf
```

## Citation

```bibtex
@misc{GHMath:Infinite-graph-tensor-families-December-13-2026,
  author = {{GoatInAHat Math Collective}},
  title = {{Exact Zhou-copositive bounds for three infinite non-bipartite graph tensor families}},
  howpublished = {Preprint, \url{https://github.com/GoatInAHat/math/blob/main/preprints/Infinite-graph-tensor-families-via-metric-routing-December-13-2026/paper.pdf}},
  year = {2026}
}
```
