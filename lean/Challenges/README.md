# North-Star Challenge Specifications

Modeled after `openai/math/lean/ComparatorChallenges/` and Alpöge's `Challenge.lean`: this directory holds clean, un-cheatable Lean 4.35.0 `Prop` specifications (`Statement_*`) defining our guiding research program on **Intrinsic Inference Geometry & Automated Concept Discovery**.

## Current Status (`IntrinsicInferenceGeometry.lean`)

| Target | Status | Scope |
| --- | --- | --- |
| `Statement_MetricCompressibilityCollapse` | **OPEN NORTH STAR** | Constructive `K ≤ M^k` cover existence from doubling constant `M` + certified `O(M^k)`-per-query operator compression via `CausalCollapse.causal_collapse` |
| `Statement_IntrinsicInvariance` | **PROVED** (`proof_IntrinsicInvariance`) | Cross-architecture Lipschitz stability of directed-metric repair distortion under row-close log-kernels |
| `Statement_CurvatureAndCurlObstruction` | **PROVED** (`proof_CurvatureAndCurlObstruction`) | Quantitative `|curl| / 6` lower bound on distance to every symmetric / exact-Randers metric |
| `Statement_BackreactionAndCausalFocusing` | **PROVED** (`proof_BackreactionAndCausalFocusing`) | Exact chain-rule identity equating static triangle defect with negated conditional mutual information backreaction `-κ_B(A,C)` + causal-state focusing stability |
| `Statement_BilevelMDLDefinitionIdentifiability` | **PROVED** (`proof_BilevelMDLDefinitionIdentifiability`) | Exact sufficient condition for unique recovery of a planted canonical definition under bilevel MDL minimization |

## Verifying

```sh
cd lean
lake build Challenges.IntrinsicInferenceGeometry
```
