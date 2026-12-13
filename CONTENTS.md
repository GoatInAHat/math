# Mathematics manuscript collection

**3 manuscripts covering 3 result families (100% of top-line unconditional metric theorems formalized in Lean 4.35.0).**

## Manuscript map

Each result description is followed by its constituent manuscript, abstract, and Lean verification scope. Paper titles link directly to compiled PDFs.

<a id="family-001"></a>
<table>
<thead><tr><th>Result</th></tr></thead>
<tbody><tr>
<td>

**001. Metric-routing duality and directed metric repair.** Unifies primal directed-metric repair for finite log-kernels with dual multicommodity path routing over Zhou-copositive pseudometrics. Proves exact minimax duality for directed pseudometric repair distortion $\varepsilon_*$ via Bellman–Ford closure, finite pigeonhole cycle deletion, and Johnson potentials; establishes the exact-1-form Randers zero-circulation obstruction and a sharp product-formula two-error rigidity threshold; and proves the Master Metric-Routing Collapse Theorem certifying weighted graph bounds from multicommodity path routings against Zhou mass densities. ([Lean](lean/docs/001.md))

</td>
</tr></tbody>
<tbody><tr>
<td>

&emsp;[Metric-routing duality and directed metric repair](preprints/Metric-routing-duality-and-directed-metric-repair-December-13-2026/paper.pdf) · [README](preprints/Metric-routing-duality-and-directed-metric-repair-December-13-2026/README.md) · [LaTeX](preprints/Metric-routing-duality-and-directed-metric-repair-December-13-2026/build/main.tex)

We unify two metric-cone optimization problems through a single primal–dual shortest-path/multicommodity-routing framework, completely formalized in zero-dependency Lean 4.35.0. On the primal side, we prove exact minimax duality for approximating any finite log-kernel $L$ by a nonnegative directed pseudometric plus key biases, alongside a Randers zero-circulation obstruction and a sharp modular + archimedean rigidity threshold. On the dual side, we prove the Master Metric-Routing Collapse Theorem bounding $\sum W_{uv} d_{uv}$ over all Zhou-copositive pseudometrics from any dominating multicommodity path routing.

</td>
</tr></tbody>
</table>

<a id="family-002"></a>
<table>
<thead><tr><th>Result</th></tr></thead>
<tbody><tr>
<td>

**002. Infinite graph tensor families via metric routing.** Instantiates Family 001's Metric-Routing Collapse to prove unconditional Zhou-copositive metric upper bounds (without $\mathrm{CAT}(0)$ curvature) for three infinite non-bipartite graph families—all even Möbius ladders $M_{4k}$ ($6k-2$), all odd prisms $C_{2k+1}\square K_2$ ($6k+1$), and all bridge-glued $K_{2k}^-$ spindles ($2k^2$, specializing to the Moser spindle at $k=2$)—plus circulants $C_9(1,2)$ ($27/2 > \mathrm{MaxCut}=12$, matching $L_3$) and $C_8(1,2)$ ($12$). Conditional on Zhou (arXiv:2610.34273v3), this determines exact asymptotic graph tensor rank for every Möbius ladder, prism, and bridge-glued $K_{2k}^-$ spindle over every field. ([Lean](lean/docs/002.md))

</td>
</tr></tbody>
<tbody><tr>
<td>

&emsp;[Exact Zhou-copositive bounds for three infinite non-bipartite graph tensor families](preprints/Infinite-graph-tensor-families-via-metric-routing-December-13-2026/paper.pdf) · [README](preprints/Infinite-graph-tensor-families-via-metric-routing-December-13-2026/README.md) · [LaTeX](preprints/Infinite-graph-tensor-families-via-metric-routing-December-13-2026/build/main.tex)

Instantiating linear metric routing over arbitrary linearly ordered fields, we establish sharp unconditional Zhou-copositive bounds for $M_{4k}$ ($k\ge 1$), $C_{2k+1}\square K_2$ ($k\ge 1$), bridge-glued $K_{2k}^-$ spindles ($k\ge 2$), $C_9(1,2)$, and $C_8(1,2)$. Notably, $C_9(1,2)$ attains strict super-MaxCut equality ($27/2 > 12$) without $\mathrm{CAT}(0)$ curvature.

</td>
</tr></tbody>
</table>

<a id="family-003"></a>
<table>
<thead><tr><th>Result</th></tr></thead>
<tbody><tr>
<td>

**003. Quadratic Ptolemy certificates, CAT(0) separation for the icosahedron, and curvature barriers.** Moves beyond linear metric routing into degree-2 four-point Ptolemy / $\mathrm{CAT}(0)$ obstructions. Proves the general **Polarized Quadratic Routing Collapse Theorem** in Lean 4.35.0 (`QuadraticRouting.lean`), establishes $U_{\mathrm{CAT}}(\mathrm{Icosa}) \le 2097/100 < 21$ in Lean 4.35.0 and **$U_{\mathrm{CAT}}(\mathrm{Icosa}) < 1023/50 = 20.46$** via an exact 2,211-monomial integer certificate (removing 71% of the gap to $L_3 = 81/4$), paired with exact enumeration ($L_3 = 81/4$) and local rigidity within $\ell_\infty$-distance $1/1220$ of every optimal $(9,9,9)$ table. Also gives independent edge-supported quadratic Ptolemy certificates for odd cycles $C_7..C_{15}$ (explicitly crediting Wang, Cao, Li, and Gao, arXiv:2611.37796v1, for prior odd-cycle rank determination) and an exact Euclidean Fermat–Weber barrier isolating $\sigma_3(\mathbb{F}) \in [2/\sqrt{3}, 10161/8503]$ strictly off the flat face to $2.0698 < S \le 9/4$. ([Lean](lean/docs/003.md))

</td>
</tr></tbody>
<tbody><tr>
<td>

&emsp;[Quadratic Ptolemy certificates, CAT(0) separation for the icosahedron, and curvature barriers](preprints/Quadratic-Ptolemy-certificates-and-CAT0-separation-for-the-icosahedron-December-13-2026/paper.pdf) · [README](preprints/Quadratic-Ptolemy-certificates-and-CAT0-separation-for-the-icosahedron-December-13-2026/README.md) · [LaTeX](preprints/Quadratic-Ptolemy-certificates-and-CAT0-separation-for-the-icosahedron-December-13-2026/build/main.tex)

We prove an unconditional nonsymmetric 12-point Ptolemy + Zhou copositivity upper bound $2097/100 < 21$ for the icosahedron in Lean 4.35.0, certify local rigidity within radius $1/1220$ around every optimal $(9,9,9)$ three-block configuration ($L_3 = 81/4$), record independent edge-supported quadratic Ptolemy certificates for odd cycles $C_7..C_{15}$, and establish an exact Euclidean Fermat–Weber barrier for Zhou Problem 8.3.

</td>
</tr></tbody>
</table>
