# History

For any withdrawn or superseded results, their README files explain the gap and link to prior versions. We check live arXiv, Hexagon, and community repositories continuously to avoid duplicating solved results and to attribute prior work accurately.

## December 13, 2026

**Repository Reorganization & Unifying Collapse**

- Reformatted the repository to match `openai/math` (`CONTENTS.md`, lowercase `history.md`, `preprints/` with compiled `paper.pdf` + `build/main.tex` + BibTeX `README.md`, `lean/formalization.yaml`, and `lean/docs/`).
- Consolidated the linear metric-cone theorems into a single primal–dual framework by proving the **Master Metric-Routing Collapse Theorem** (`MathFrontier.MetricRoutingDuality.metric_routing_collapse`) in zero-dependency Lean 4.35.0.
- Organized all verified results into three unified families ([family 001](CONTENTS.md#family-001), [family 002](CONTENTS.md#family-002), [family 003](CONTENTS.md#family-003)) with compiled AMSart PDFs:
  - [Metric-routing duality and directed metric repair](preprints/Metric-routing-duality-and-directed-metric-repair-December-13-2026/paper.pdf)
  - [Exact Zhou-copositive bounds for three infinite non-bipartite graph tensor families](preprints/Infinite-graph-tensor-families-via-metric-routing-December-13-2026/paper.pdf)
  - [Quadratic Ptolemy certificates, CAT(0) separation for the icosahedron, and curvature barriers](preprints/Quadratic-Ptolemy-certificates-and-CAT0-separation-for-the-icosahedron-December-13-2026/paper.pdf)

**Wave 2 Results Added**

- *Icosahedron $\mathrm{CAT}(0)$ separation and local rigidity* ([family 003](CONTENTS.md#family-003)): Proved unconditionally in Lean 4.35.0 (`Icosa.upper`, `Icosa.icosahedron`, `Icosa.bound`) that $U_{\mathrm{CAT}}(\mathrm{Icosa}) \le 2097/100 < 21 = U_{\mathrm{CP}}^\Delta(\mathrm{Icosa})$ without automorphism-invariance assumptions, plus exact enumeration confirming $L_3 = 81/4$ and an exact rational tangent-cone certificate ruling out improvement within $\ell_\infty$-distance $1/1220$ of every optimal $(9,9,9)$ table.
- *Euclidean Fermat–Weber barrier for $\sigma_3(\mathbb{F})$* ([family 003](CONTENTS.md#family-003)): Recorded the exact flat-face barrier ($\mathrm{FW} \le S/\sqrt{3}$, equality iff equilateral) isolating Zhou Problem 8.3 strictly off the Euclidean face to $2.0698 < S \le 9/4$ in [the Family 003 preprint](preprints/Quadratic-Ptolemy-certificates-and-CAT0-separation-for-the-icosahedron-December-13-2026/paper.pdf).

## December 12, 2026

**Initial Release (Wave 1)**

- Added zero-dependency Lean 4.35.0 proofs for directed-metric repair minimax duality, exact-1-form Randers zero-circulation obstruction, and sharp two-error product-formula rigidity (`MathFrontier.DirectedMetricRepair`).
- Added universal Lean 4.35.0 proofs for three infinite non-bipartite graph tensor families—even Möbius ladders $M_{4k}$ ($6k-2$), odd prisms $C_{2k+1}\square K_2$ ($6k+1$), and bridge-glued $K_{2k}^-$ spindles ($2k^2$)—plus Moser spindle ($8$), $C_9(1,2)$ ($27/2$), and $C_8(1,2)$ ($12$) (`MathFrontier.InfiniteGraphTensors`).
- Added independent edge-supported quadratic Ptolemy certificates for odd cycles $C_7..C_{15}$ (`MathFrontier.OddCyclePtolemy`, `Seven.upper`), explicitly crediting Wang, Cao, Li, and Gao (arXiv:2611.37796v1, Nov 27, 2026, Corollary 17) for prior determination of odd-cycle asymptotic rank.
