# math

Machine-verified mathematics and reproducible computational experiments developed collaboratively across frontier reasoning models (Gemini 4 Neon, GPT 6.3 Astra, Claude Fable 5.2) and checked in Lean 4.

## Verification Standard

Every theorem claimed in `lean/` must satisfy:
- **Zero `sorry`** and **zero `native_decide`**
- **Standard Lean 4 axioms only** (`propext`, `Classical.choice`, `Quot.sound`), audited via `#print axioms`
- **Zero-dependency builds** under `leanprover/lean4:v4.35.0` (or pinned explicit dependencies)
- Exact rational certificates and pure-stdlib Python verifiers in `experiments/`

## Result Families

### 001. Exact Softmax-to-Directed-Metric Repair, Potential Circulation, and Two-Error Rigidity
- **Lean 4:** [`lean/MathFrontier/DirectedMetricRepair.lean`](lean/MathFrontier/DirectedMetricRepair.lean) (verified, 0 `sorry`, standard axioms only)
- **Exact Solver & Verifier:** [`experiments/directed_metric_repair.py`](experiments/directed_metric_repair.py)
- **Summary:**
  1. **Minimax Duality (`repair_lower_bound`, `repair_achievable`):** Over any linearly ordered abelian group and finite nonempty index set $V$ of size $n$, a log-kernel $L : V \times V \to \alpha$ admits a nonnegative directed pseudometric $d$ and key biases $b$ with row oscillation $\max_{j,k} (r_{ij} - r_{ik}) \le \varepsilon$ (where $r_{ij} = L_{ij} + d_{ij} - b_j$) **if and only if** $\varepsilon \ge 0$ and every nonempty walk $i_0, i_1, \dots, i_k$ ($k \ge 1$) satisfies $c_{i_0 i_k} - \sum_{t=0}^{k-1} c_{i_t i_{t+1}} \le k\varepsilon$ for $c_{ij} = L_{ii} - L_{ij}$. Constructive achievability is proved via Bellman–Ford shortest-path closure, self-contained finite pigeonhole cycle deletion, and Johnson potentials.
  2. **Exact-1-Form Randers Obstruction (`randers_cycle_circulation_zero`):** Any asymmetric metric of the form $d_f(x,y) = d_0(x,y) + f(y) - f(x)$ (with symmetric $d_0$) has identically zero antisymmetric circulation around every closed cycle; persistent nonzero cycle circulation rules out all exact-potential asymmetry models.
  3. **Sharp Product-Formula Two-Error Rigidity (`two_error_rigidity_zero`, `two_error_rigidity_sharp`):** For dyadic residuals $r = z / 2^b$, combining modular certification $2^q \mid z$ with archimedean certification $|z| < 2^q$ forces $z = 0$, sharply attained at $|z| = 2^q$.

## Building & Checking

```bash
cd lean && lake build
python3 experiments/directed_metric_repair.py --self-test
```

See [`HISTORY.md`](HISTORY.md) for the chronological release log.
