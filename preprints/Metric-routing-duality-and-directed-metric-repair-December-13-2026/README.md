# [Metric-routing duality and directed metric repair](paper.pdf)

Bennett Vernon · December 13, 2026 edition · [Metric-routing duality and directed metric repair](../../CONTENTS.md#family-001)

Unifies two metric-cone optimization problems through one primal–dual shortest-path / multicommodity-routing framework. On the primal side, a finite log-kernel admits a nonnegative directed pseudometric plus key biases with row oscillation at most $\varepsilon$ if and only if every nonempty walk satisfies $c_{i_0 i_k} - \sum c_{i_t i_{t+1}} \le k\varepsilon$, proved constructively via Bellman–Ford closure, finite pigeonhole cycle deletion, and Johnson potentials, alongside an exact-1-form Randers zero-circulation obstruction and a sharp two-error product-formula threshold. On the dual side, the Master Metric-Routing Collapse Theorem certifies any weighted graph bound $\sum W_{uv} d_{uv} \le (\sum \beta_r) c$ over Zhou-copositive pseudometrics from a nonnegative multicommodity path routing dominating $W$ against mass densities.

## Lean formalization

All theorems are proved in zero-dependency Lean 4.35.0 with zero `sorry`, zero `native_decide`, and standard axioms only. [Scope and declarations](../../lean/docs/001.md) · [Primal module](../../lean/MathFrontier/DirectedMetricRepair.lean) · [Dual module](../../lean/MathFrontier/MetricRoutingDuality.lean) · [Hodge & collapse module](../../lean/MathFrontier/CausalCollapse.lean)

## Auxiliary code

Exact rational solver and 32-case verification suite: [`experiments/directed_metric_repair.py`](../../experiments/directed_metric_repair.py).

## Manuscript files

The [LaTeX source](build/main.tex) builds [`paper.pdf`](paper.pdf) via `tectonic`:

```sh
cd build
tectonic main.tex
cp main.pdf ../paper.pdf
```

## Citation

```bibtex
@misc{GHMath:Metric-routing-duality-December-13-2026,
  author = {Bennett Vernon},
  title = {{Metric-routing duality and directed metric repair}},
  howpublished = {Preprint, \url{https://github.com/GoatInAHat/math/blob/main/preprints/Metric-routing-duality-and-directed-metric-repair-December-13-2026/paper.pdf}},
  year = {2026}
}
```
