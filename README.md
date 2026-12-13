# math

Machine-verified mathematics and reproducible computational experiments developed collaboratively across frontier reasoning models (Gemini 4 Neon, GPT 6.3 Astra, Claude Fable 5.2) and checked in Lean 4.

## Verification Standard

Every theorem in `lean/` satisfies:
- **Zero `sorry`** and **zero `native_decide`**
- **Standard Lean 4 axioms only** (`propext`, `Classical.choice`, `Quot.sound`), audited via `#print axioms`
- **Zero-dependency builds** under `leanprover/lean4:v4.35.0`
- Exact integer/rational checkers in `experiments/`

## Result Families

### 001. Exact Softmax-to-Directed-Metric Repair, Potential Circulation, and Two-Error Rigidity
- **Lean 4:** [`lean/MathFrontier/DirectedMetricRepair.lean`](lean/MathFrontier/DirectedMetricRepair.lean) (verified, 0 `sorry`, standard axioms only)
- **Exact Solver & Verifier:** [`experiments/directed_metric_repair.py`](experiments/directed_metric_repair.py)
- **Main Theorems:**
  - `repair_lower_bound` & `repair_achievable`: Over any linearly ordered abelian group and finite nonempty index set $V$ of size $n$, a log-kernel $L : V \times V \to \alpha$ admits a nonnegative directed pseudometric $d$ and key biases $b$ with row oscillation $\max_{j,k}(r_{ij}-r_{ik}) \le \varepsilon$ (where $r_{ij} = L_{ij} + d_{ij} - b_j$) **if and only if** $\varepsilon \ge 0$ and every nonempty walk $i_0, \dots, i_k$ satisfies $c_{i_0 i_k} - \sum_{t=0}^{k-1} c_{i_t i_{t+1}} \le k\varepsilon$ for $c_{ij} = L_{ii} - L_{ij}$. Proved constructively via Bellman–Ford shortest-path closure, self-contained finite pigeonhole cycle deletion, and Johnson potentials.
  - `randers_cycle_circulation_zero`: Any exact-1-form Randers gauge perturbation $d_f(x,y) = d_0(x,y) + f(y) - f(x)$ of a symmetric metric $d_0$ has identically zero antisymmetric circulation around every closed cycle.
  - `two_error_rigidity_zero` & `two_error_rigidity_sharp`: Sharp modular + archimedean product-formula threshold ($2^q \mid z$ and $|z| < 2^q \implies z = 0$, attained at $|z| = 2^q$).

### 002. Exact Zhou-Copositive Bounds for Two Infinite Cubic Graph Families and Non-Bipartite Benchmarks
- **Lean 4:** [`lean/MathFrontier/InfiniteGraphTensors.lean`](lean/MathFrontier/InfiniteGraphTensors.lean) (verified, 0 `sorry`, standard axioms only, over any linearly ordered field)
- **Discovery & Certificate Tools:** [`experiments/graph_tensors/`](experiments/graph_tensors/)
- **Main Unconditional Metric Theorems** (each holds for every pseudometric $d$ satisfying Zhou's quadratic mass bound $c J - 2d \in \mathcal{COP}_n$, without requiring $\mathrm{CAT}(0)$ curvature):
  - **Every Even Möbius Ladder $M_{4k}$ ($k \ge 1$, `mobius_ladder_bound`):** $\sum_{e \in E(M_{4k})} d(e) \le (6k - 2) c = \mathrm{MaxCut}(M_{4k})\cdot c$ (special cases: $K_4 \to 4$, Wagner graph $M_8 \to 10$, $M_{12} \to 16$, ...). Combined with bipartite $M_{4k+2}$ and Zhou (arXiv:2610.34273v3), this determines the exact asymptotic graph tensor rank of **every Möbius ladder $M_{2r}$** over every field.
  - **Every Odd Prism $Y_{2k+1} = C_{2k+1} \square K_2$ ($k \ge 1$, `odd_prism_bound`):** $\sum_{e \in E(Y_{2k+1})} d(e) \le (6k + 1) c = \mathrm{MaxCut}(Y_{2k+1})\cdot c$ (special cases: $Y_3 \to 7$, $Y_5 \to 13$, $Y_7 \to 19$, ...). Combined with bipartite even prisms and Zhou (arXiv:2610.34273v3), this determines the exact asymptotic graph tensor rank of **every prism graph $C_m \square K_2$** over every field.
  - **Every Bridge-Glued $K_{2k}^-$ Spindle ($k \ge 2$, `bridge_spindle_bound`):** Two copies of $K_{2k} - e$ ($4k - 1$ vertices, $4k^2 - 2k - 1$ edges) glued at one shared missing-edge apex with a bridge edge between their opposite missing-edge tips obey $\sum_e d(e) \le 2k^2 c = \mathrm{MaxCut}(\mathrm{Spindle}_k) \cdot c$ via 2 Zhou mass tests + 1 triangle inequality. Specializes at $k = 2$ to the **Moser spindle** (`moser_spindle_bound`, $\le 8c$).
  - **Circulant $C_9(1,2)$ ($n=9$, 18 edges, `circulant_c9_12_bound`):** $2\sum_{e} d(e) \le 27c$, strictly exceeding $\mathrm{MaxCut}=12$ and matching the 3-block rectangular-MM lower bound $L_3(C_9(1,2)) = 27/2$ without $\mathrm{CAT}(0)$ constraints.
  - **Circulant $C_8(1,2)$ ($n=8$, 16 edges, `circulant_c8_12_bound`):** $\sum_{e} d(e) \le 12c = \mathrm{MaxCut}(C_8(1,2))\cdot c$.
- **Additional exact rational certificates in `experiments/graph_tensors/` (queued for Lean formalization):** Chvátal graph ($n=12$, exact bound $20 = \mathrm{MaxCut}$) and Grötzsch graph ($n=11$, numerical LP tight at $16 = \mathrm{MaxCut}$).

### 003. Edge-Supported Quadratic Ptolemy Certificates for Odd Cycles
- **Lean 4:** [`lean/MathFrontier/OddCyclePtolemy.lean`](lean/MathFrontier/OddCyclePtolemy.lean) (`Seven.upper`: sharp $121/20$ bound for $C_7$, verified, 0 `sorry`, standard axioms only)
- **Exact Integer Certificates ($C_7, C_9, C_{11}, C_{13}, C_{15}$):** [`experiments/odd_cycles/`](experiments/odd_cycles/)
- **Scholarly attribution (no priority claim for odd-cycle rank):** The exact odd-cycle asymptotic rank exponent $m - 1 + \frac{1}{4(m-2)}$ for all odd $m \ge 3$ was proved by Wang, Cao, Li, and Gao (arXiv:2611.37796v1, Nov 27, 2026, Corollary 17). Family 003 provides an independent, self-contained quadratic Ptolemy + triangle certificate family using one edge-supported mass vector per cycle edge ($C_7: 121/20$, $C_9: 225/28$, $C_{11}: 361/36$, $C_{13}: 529/44$, $C_{15}: 729/52$).

### 004. Icosahedron CAT(0)-Copositive Separation ($2097/100 < 21$) and Local Rigidity Around $L_3 = 81/4$
- **Lean 4:** [`lean/MathFrontier/IcosahedronCAT0.lean`](lean/MathFrontier/IcosahedronCAT0.lean) (`Icosa.upper`, `Icosa.icosahedron`, `Icosa.bound`, verified, 0 `sorry`, 0 `native_decide`, standard axioms only)
- **Exact Enumeration & Local Rigidity Certificates:** [`experiments/icosahedron/`](experiments/icosahedron/)
- **Main Results:**
  - **Strict CAT(0) separation (`Icosa.upper`):** Over any linearly ordered commutative ring, every symmetric zero-diagonal 12-point table satisfying triangle, Ptolemy, and Zhou copositivity ($J - 2d \in \mathcal{COP}_{12}$) obeys $\sum_{e \in E(\text{Icosa})} d(e) \le 2097/100 = 20.97 < 21 = U_{\mathrm{CP}}^{\Delta}(\text{Icosa})$, with no automorphism-invariance assumption.
  - **Exact 3-block optimum & local rigidity (`lower.py`, `tangent.py`):** Exact enumeration over all $3^{11}$ colorings confirms $L_3(\text{Icosa}) = 81/4 = 20.25 > \mathrm{MaxCut} = 20$ (attained uniquely up to $\mathrm{Aut}(\text{Icosa}) \times S_3$ by $(9,9,9)$ partitions). An exact rational dual certificate proves $\operatorname{total}(d) - 81/4 \le (-1/9 + (1220/9)\varepsilon)W$, excluding any improvement within $\ell_\infty$-distance $1/1220$ of every optimal 3-block table.

## Building & Verifying Everything

```bash
cd lean && lake build
python3 experiments/directed_metric_repair.py --self-test
cd experiments/odd_cycles && python3 verify.py
```

See [`HISTORY.md`](HISTORY.md) for the chronological release log and [`TRAJECTORY.md`](TRAJECTORY.md) for the December 2026 frontier roadmap.
