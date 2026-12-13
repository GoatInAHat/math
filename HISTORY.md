# History

## December 12–13, 2026

**Initial Release — Family 001**
- Added zero-dependency Lean 4.35.0 formalization [`lean/MathFrontier/DirectedMetricRepair.lean`](lean/MathFrontier/DirectedMetricRepair.lean) proving:
  - `repair_lower_bound` (soundness of the exact walk-defect lower bound for directed-metric repair)
  - `repair_achievable` (constructive Bellman–Ford + pigeonhole + Johnson-potential achievability)
  - `randers_cycle_circulation_zero` (exact-1-form Randers gauge zero-circulation obstruction)
  - `two_error_rigidity_zero` and `two_error_rigidity_sharp` (sharp modular + archimedean rigidity threshold)
- Added pure-stdlib exact rational solver and self-test suite [`experiments/directed_metric_repair.py`](experiments/directed_metric_repair.py).
