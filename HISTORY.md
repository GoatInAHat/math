# History

## December 12–13, 2026

**Family 004 & Wave 2 Barrier Analysis Added**
- **Family 004 ([`lean/MathFrontier/IcosahedronCAT0.lean`](lean/MathFrontier/IcosahedronCAT0.lean) + `experiments/icosahedron/`):** Machine-verified nonsymmetric 12-point Ptolemy + Zhou copositivity theorem proving $U_{\mathrm{CAT}}(\text{Icosahedron}) \le 2097/100 = 20.97 < 21 = U_{\mathrm{CP}}^\Delta(\text{Icosahedron})$ (0 `sorry`, 0 `native_decide`, standard axioms only), plus exact enumeration confirming $L_3 = 81/4$ and an exact rational local-rigidity certificate excluding improvement within $\ell_\infty$-distance $1/1220$ of every optimal 3-block table.
- **Wave 2 Barrier Analysis ([`TRAJECTORY.md`](TRAJECTORY.md)):** Recorded the exact Euclidean Fermat–Weber barrier for Zhou Problem 8.3 ($\sigma_3(\mathbb{F}) \in [2/\sqrt{3}, 10161/8503]$): flat configurations cap at $2/\sqrt{3}$ (equilateral only), and Reshetnyak majorization gives $S/\sqrt{3} < 10161/8503$ for $S < 2.0698$, isolating the entire open $\sigma_3$ gap strictly to curved $\mathrm{CAT}(0)$ configurations on $2.0698 < S \le 9/4$.

**Families 002 & 003 Added**
- **Family 002 ([`lean/MathFrontier/InfiniteGraphTensors.lean`](lean/MathFrontier/InfiniteGraphTensors.lean)):** Machine-verified unconditional Zhou-copositive metric upper bounds over arbitrary linearly ordered fields (0 `sorry`, 0 `native_decide`, standard axioms only):
  - `mobius_ladder_bound`: $\forall k \ge 1$, every even Möbius ladder $M_{4k}$ obeys $\sum_e d(e) \le (6k-2)c$ (determining exact asymptotic rank for all Möbius ladders $M_{2r}$, including Wagner $M_8$).
  - `odd_prism_bound`: $\forall k \ge 1$, every odd prism $C_{2k+1} \square K_2$ obeys $\sum_e d(e) \le (6k+1)c$ (determining exact asymptotic rank for all prism graphs $C_m \square K_2$).
  - `moser_spindle_bound`: Moser spindle $\le 8c$ (2 mass tests + 1 triangle).
  - `circulant_c9_12_bound`: Circulant $C_9(1,2) \le (27/2)c$ (strictly above MaxCut $= 12$, matching $L_3 = 27/2$ without $\mathrm{CAT}(0)$).
  - `circulant_c8_12_bound`: Circulant $C_8(1,2) \le 12c$.
  - Added symmetry-reduced LP and exact rational certificate tools in `experiments/graph_tensors/` (also verifying exact rational certificate for Chvátal $= 20$ and tight LP for Grötzsch $= 16$).
- **Family 003 ([`lean/MathFrontier/OddCyclePtolemy.lean`](lean/MathFrontier/OddCyclePtolemy.lean) + `experiments/odd_cycles/`):** Independent Lean 4.35.0 proof of `Seven.upper` ($C_7 \le 121/20$) and exact integer Ptolemy certificates for $C_7, C_9, C_{11}, C_{13}, C_{15}$ (explicitly citing Wang, Cao, Li, and Gao, arXiv:2611.37796v1, for prior determination of odd-cycle asymptotic rank).

**Initial Release — Family 001**
- Added zero-dependency Lean 4.35.0 formalization [`lean/MathFrontier/DirectedMetricRepair.lean`](lean/MathFrontier/DirectedMetricRepair.lean) and exact rational verifier [`experiments/directed_metric_repair.py`](experiments/directed_metric_repair.py).
