# Working Notes & Partial Progress

This directory (together with `lean/MathFrontier/Notes/`) holds verified partial progress and alternative certificates that are **not** finished standalone preprints.

1. **Icosahedron $\mathrm{CAT}(0)$ Partial Progress ($81/4 = 20.25 \le U_{\mathrm{CAT}}(\mathrm{Icosa}) < 1023/50 = 20.46 < 21 = U_{\mathrm{CP}}^{\Delta}$):**
   - **Lean 4 (`lean/MathFrontier/Notes/IcosahedronCAT0.lean`):** Unconditional, nonsymmetric 12-point Ptolemy + Zhou proof of $U_{\mathrm{CAT}}(\mathrm{Icosa}) \le 2097/100 = 20.97 < 21$ (0 `sorry`, standard axioms only).
   - **Lean 4 (`lean/MathFrontier/Notes/QuadraticRouting.lean`):** General polarized slack-product quadratic contradiction helper (`Quadratic.polarization`, `Quadratic.quadratic_routing_collapse`, `Quadratic.zhou_collapse`, 0 `sorry`, standard axioms only).
   - **Exact Python integer certificate (`experiments/icosahedron/verify_2046.py` + `cert.json`):** Verifies $U_{\mathrm{CAT}}(\mathrm{Icosa}) < 1023/50 = 20.46$ across all 2,211 quadratic monomials and 120 automorphisms (Python-checked, not Lean-elaborated).
   - **Exact enumeration & local rigidity (`experiments/icosahedron/lower.py`, `tangent.py`):** Confirms $L_3 = 81/4$ and excludes improvement within $\ell_\infty$-distance $1/1220$ of all 40 optimal $(9,9,9)$ tables.
   - **Status:** Partial progress only; the remaining $[20.25, 20.46)$ gap is open.

2. **Odd Cycles $C_7$--$C_{15}$ Alternative Certificates (Not New Rank Results):**
   - The exact odd-cycle asymptotic rank exponent $m - 1 + \frac{1}{4(m-2)}$ was established by Wang, Cao, Li, and Gao (arXiv:2611.37796v1, Nov 27, 2026, Corollary 17).
   - `lean/MathFrontier/Notes/OddCyclePtolemy.lean` (`Seven.upper`, $C_7 \le 121/20$) and `experiments/odd_cycles/` ($C_7..C_{15}$) record an independent edge-supported quadratic Ptolemy certificate family only; no priority is claimed.
