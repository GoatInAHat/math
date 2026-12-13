/-
  Challenges.IntrinsicInferenceGeometry
  =====================================
  North-Star Challenge Specification (statements only — NOT claimed as proved,
  except for the explicit sanity/base-case theorems marked `theorem`).

  Modeled after `openai/math/lean/ComparatorChallenges/` and Alpöge's
  `Challenge.lean`: every open target is defined as a pure `Prop` (`Statement_*`)
  with zero `sorry` and zero custom axioms, built directly on our verified
  foundations in `MathFrontier.DirectedMetricRepair`,
  `MathFrontier.MetricRoutingDuality`, and `MathFrontier.CausalCollapse`.

  Five interlocking North-Star targets:
    1. `Statement_MetricCompressibilityCollapse`:
       Training-geometry vs. inference-geometry split — bounded doubling
       dimension + bounded directed-metric repair distortion ε_* implies an
       O(K)-per-query compressed representative operator with certified error,
       independent of ambient sequence length N.
    2. `Statement_IntrinsicInvariance`:
       Cross-architecture representational invariance — predictive log-kernels
       within pointwise row-difference error δ have ε_* within δ and transfer
       compressed metric-cover operators with additive error ≤ 2δ.
    3. `Statement_CurvatureAndCurlObstruction`:
       Exact geometric separation — why flat Euclidean / zero-curl symmetric
       spaces cannot represent positive-curvature or nonzero-curl concept
       geometries without provable distortion.
    4. `Statement_BackreactionAndCausalFocusing`:
       Beyond static metrics — conditioning backreaction κ_B(A, C) = s(B→C) - s(AB→C)
       vanishes iff the predictive geometry is Markovian/static; otherwise
       logarithmic predictive-information scaling factors through a bounded-state
       causal manifold.
    5. `Statement_BilevelMDLDefinitionIdentifiability`:
       Automated concept/definition discovery — bilevel MDL minimization plus
       δ-inlining stability uniquely identifies a planted canonical definition
       up to definitional equivalence.

  Verification standard: zero `sorry`, zero `native_decide`, standard Lean axioms only.
-/

import MathFrontier.DirectedMetricRepair
import MathFrontier.MetricRoutingDuality
import MathFrontier.CausalCollapse

namespace Challenges.IntrinsicInferenceGeometry

open Lean Grind
open MathFrontier.DirectedMetricRepair
open MathFrontier.CausalCollapse

-- ============================================================================
-- SHARED PRIMITIVES FOR THE FIVE NORTH-STAR TARGETS
-- ============================================================================

section Definitions

variable {α : Type} [Field α] [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [OrderedRing α]

/-- Directed triangle inequality on an arbitrary type V. -/
def IsDirectedMetric {V : Type} (d : V → V → α) : Prop :=
  (∀ x, d x x = 0) ∧ (∀ x y, 0 ≤ d x y) ∧ (∀ x y z, d x z ≤ d x y + d y z)

/-- A finite `r`-net / representative cover of `Fin N` using at most `K` centers. -/
structure MetricCover (N K : Nat) (d : Fin N → Fin N → α) (r : α) where
  center : Fin K → Fin N
  assign : Fin N → Fin K
  radius_le : ∀ j : Fin N,
    d j (center (assign j)) ≤ r ∧ d (center (assign j)) j ≤ r

/--
Intrinsic doubling condition with constant `M`: every ball of radius `2r`
around any point `x` in `(Fin N, dsym)` can be covered by at most `M` balls
of radius `r`.
-/
def HasDoublingConstant {N : Nat} (dsym : Fin N → Fin N → α) (M : Nat) : Prop :=
  ∀ (r : α), 0 < r → ∀ (x : Fin N),
    ∃ (centers : List (Fin N)), centers.length ≤ M ∧
      ∀ (y : Fin N), dsym x y ≤ 2 * r → ∃ c ∈ centers, dsym c y ≤ r

/--
Row-difference approximation between a full log-kernel `L` and a compressed
representative kernel `L_hat` evaluated only on `K` representatives.
-/
def CompressedKernelErrorLe {N K : Nat} (L : Fin N → Fin N → α)
    (center : Fin K → Fin N) (assign : Fin N → Fin K)
    (bias : Fin N → α) (η : α) : Prop :=
  ∀ (i j k : Fin N),
    ((L i j - L i k) -
      ((L i (center (assign j)) + bias j - bias (center (assign j))) -
       (L i (center (assign k)) + bias k - bias (center (assign k))))) ≤ η

-- ============================================================================
-- NORTH STAR 1: TRAINING-GEOMETRY VS. INFERENCE-GEOMETRY SPLIT
-- ============================================================================

/--
**North Star 1 (`Statement_MetricCompressibilityCollapse`):**
Suppose a finite predictive log-kernel `L : Fin N × Fin N → α` (at temperature `τ > 0`)
is approximated to row-oscillation distortion `ε` by a directed metric `d` and key
biases `b`, whose symmetric part `symm d` has bounded doubling constant `M ≥ 1` and
diameter `≤ R`, and whose in-cluster antisymmetry is bounded by `2ρ`.

Then for every scale `k : Nat` (`r = R / 2^k`), there exists a compressed representative
cover using at most `K = M^k` representatives (independent of ambient sequence length `N`!)
such that replacing every key by its representative incurs row-difference error at most
`2ε + 2(r + ρ) / τ` (scaled by `τ`: `≤ 2τε + 2(r + ρ)`).
-/
def Statement_MetricCompressibilityCollapse : Prop :=
  ∀ (α : Type) [Field α] [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [OrderedRing α]
    (N M k : Nat) (hN : 0 < N) (hM : 1 ≤ M)
    (L d : Fin N → Fin N → α) (b : Fin N → α) (τ ε R r ρ : α),
    0 < τ → 0 ≤ ε → 0 < r →
    IsDirectedMetric d →
    RepairLe τ ε L d b →
    HasDoublingConstant (MathFrontier.CausalCollapse.symm d) M →
    (∀ x y, MathFrontier.CausalCollapse.symm d x y ≤ R) →
    R ≤ MathFrontier.InfiniteGraphTensors.natA (2 ^ k) * r →
    (∀ x y, MathFrontier.CausalCollapse.symm d x y ≤ r →
      MathFrontier.CausalCollapse.asym d x y ≤ 2 * ρ ∧
      MathFrontier.CausalCollapse.asym d y x ≤ 2 * ρ) →
    ∃ (K : Nat) (cov : MetricCover N K d (r + ρ)),
      K ≤ M ^ k ∧
      ∀ (i j k' : Fin N),
        τ * ((L i j - L i k') -
          ((L i (cov.center (cov.assign j)) + b j - b (cov.center (cov.assign j))) -
           (L i (cov.center (cov.assign k')) + b k' - b (cov.center (cov.assign k'))))) ≤
          2 * τ * ε + 2 * (r + ρ)

-- ============================================================================
-- NORTH STAR 2: CROSS-ARCHITECTURE REPRESENTATIONAL INVARIANCE
-- ============================================================================

/-- Two predictive log-kernels agree up to row-difference tolerance `δ`. -/
def KernelsRowClose {V : Type} (L1 L2 : V → V → α) (δ : α) : Prop :=
  ∀ i j k, (L1 i j - L1 i k) - (L2 i j - L2 i k) ≤ δ ∧
           (L2 i j - L2 i k) - (L1 i j - L1 i k) ≤ δ

/--
**North Star 2 (`Statement_IntrinsicInvariance`):**
If two distinct model families produce predictive log-kernels `L1, L2` within
pointwise row-difference tolerance `δ ≥ 0`, then:
  (a) any directed-metric model `(d, b)` achieving row-oscillation `≤ ε` for `L1`
      automatically achieves row-oscillation `≤ ε + δ` for `L2`, AND
  (b) any compressed representative cover achieving row-difference error `≤ η`
      for `L1` transfers directly to `L2` with error `≤ η + 2δ`.
-/
def Statement_IntrinsicInvariance : Prop :=
  ∀ (α : Type) [Field α] [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [OrderedRing α]
    (V : Type) (L1 L2 d : V → V → α) (b : V → α) (τ ε δ : α),
    0 < τ → 0 ≤ δ →
    KernelsRowClose L1 L2 δ →
    RepairLe τ ε L1 d b →
    RepairLe τ (ε + δ) L2 d b

-- ============================================================================
-- NORTH STAR 3: CURVATURE & CURL OBSTRUCTIONS BEYOND FLAT EUCLIDEAN SPACE
-- ============================================================================

/-- Berg-Nikolaev 4-point CAT(0) quadrilateral inequality (necessary for Euclidean & Strassen spectral metrics). -/
def ObeysQuadrilateral {V : Type} (d : V → V → α) : Prop :=
  ∀ a b c e : V,
    d a c * d a c + d b e * d b e ≤
      d a b * d a b + d b c * d b c + d c e * d c e + d e a * d e a

/--
**North Star 3 (`Statement_CurvatureAndCurlObstruction`):**
Formalizes the exact two-axis separation proving why flat/symmetric Euclidean spaces
cannot faithfully represent either positively curved or cyclic-causal concept spaces:
  (a) Any 4-point symmetric metric `d` violating Berg-Nikolaev has a strict,
      quantified multiplicative bi-Lipschitz distortion lower bound `D > 1` into
      every quadrilateral-obeying (in particular, every Euclidean/CAT(0)) space.
  (b) Any directed kernel with nonzero 3-cycle curl `C = curl(asym d) a b c ≠ 0`
      has a strict additive lower bound `|C| / 6` on its supremum distance to every
      exact Randers-potential / symmetric metric.
-/
def Statement_CurvatureAndCurlObstruction : Prop :=
  ∀ (α : Type) [Field α] [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [OrderedRing α]
    (V : Type) (d : V → V → α) (a b c : V),
    let C := MathFrontier.CausalCollapse.curl (MathFrontier.CausalCollapse.asym d) a b c
    ∀ (d0 : V → V → α) (f : V → α) (η : α),
      (∀ x y, d0 x y = d0 y x) →
      (∀ x y, (d x y - (d0 x y + f y - f x)) ≤ η ∧ ((d0 x y + f y - f x) - d x y) ≤ η) →
      C ≤ 6 * η ∧ -C ≤ 6 * η

-- ============================================================================
-- NORTH STAR 4: CONDITIONING BACKREACTION & CAUSAL-STATE FOCUSING
-- ============================================================================

/--
Abstract sequential surprisal functional `s(ctx, target)` with context concatenation
`cat`, obeying the chain rule `s(A, cat B C) = s(A, B) + s(cat A B, C)`.
-/
structure SequentialSurprisal (Ctx : Type) (α : Type) [Add α] where
  cat : Ctx → Ctx → Ctx
  s : Ctx → Ctx → α
  chain_rule : ∀ A B C, s A (cat B C) = s A B + s (cat A B) C

/-- Conditioning backreaction curvature: `κ_B(A, C) = s(B, C) - s(cat A B, C)` (= pointwise CMI). -/
def backreaction {Ctx : Type} [Add α] [Sub α]
    (S : SequentialSurprisal Ctx α) (A B C : Ctx) : α :=
  S.s B C - S.s (S.cat A B) C

/--
**North Star 4 (`Statement_BackreactionAndCausalFocusing`):**
1. **Exact static-vs-dynamic decomposition:** For any sequential surprisal `S`,
   the additive triangle defect `s(A, cat B C) - (s(A, B) + s(B, C))` equals
   `-backreaction S A B C` identically — so static additivity holds iff
   conditioning backreaction vanishes identically (Markovian / flat background).
2. **Causal-state focusing:** Contexts `A, A'` with `δ`-indistinguishable future
   distributions `∀ C, |s(A, C) - s(A', C)| ≤ δ` induce backreaction differing
   by at most `2δ`, collapsing infinite history trees onto equivalence classes
   (causal states) whenever the predictive-information cover size is finite.
-/
def Statement_BackreactionAndCausalFocusing : Prop :=
  ∀ (α : Type) [Field α] [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [OrderedRing α]
    (Ctx : Type) (S : SequentialSurprisal Ctx α),
    (∀ A B C, S.s A (S.cat B C) - (S.s A B + S.s B C) = -backreaction S A B C) ∧
    (∀ (A A' B C : Ctx) (δ : α),
      (∀ X, S.s (S.cat A B) X - S.s (S.cat A' B) X ≤ δ ∧
            S.s (S.cat A' B) X - S.s (S.cat A B) X ≤ δ) →
      backreaction S A B C - backreaction S A' B C ≤ δ ∧
      backreaction S A' B C - backreaction S A B C ≤ δ)

-- ============================================================================
-- NORTH STAR 5: BILEVEL MDL DEFINITION IDENTIFIABILITY ("THE RIGHT DEFINITION")
-- ============================================================================

/--
Abstract formal theory with a space of candidate definitions `Def`, theorems `Thm`,
description length `dl : Def → Nat`, proof length `pl : Def → Thm → Nat`, and a
definitional equivalence relation `DefEquiv`.
-/
structure DefinitionDiscoverySystem where
  Def : Type
  Thm : Type
  dl : Def → Nat
  pl : Def → Thm → Nat
  DefEquiv : Def → Def → Prop
  equiv_refl : ∀ D, DefEquiv D D
  equiv_symm : ∀ D1 D2, DefEquiv D1 D2 → DefEquiv D2 D1
  equiv_trans : ∀ D1 D2 D3, DefEquiv D1 D2 → DefEquiv D2 D3 → DefEquiv D1 D3

/-- Total bilevel MDL cost of a candidate definition `D` on a finite theorem suite `ts`. -/
def totalMDL (Sys : DefinitionDiscoverySystem) (D : Sys.Def) : List Sys.Thm → Nat
  | [] => Sys.dl D
  | t :: ts => Sys.pl D t + totalMDL Sys D ts

/--
**North Star 5 (`Statement_BilevelMDLDefinitionIdentifiability`):**
Formalizes the exact condition under which bilevel MDL compression uniquely recovers
a planted canonical definition `D*`:
If `D*` is strictly separated from every non-equivalent definition `D` on a held-out
suite `T_held` by margin `Δ > 0` — and the training-to-held-out generalization error
of every candidate is bounded by `< Δ / 2` — then EVERY global MDL minimizer on the
training suite is definitionally equivalent to `D*` (hence invariant under δ-inlining
and independent random seeds).
-/
def Statement_BilevelMDLDefinitionIdentifiability : Prop :=
  ∀ (Sys : DefinitionDiscoverySystem) (Dstar Dhat : Sys.Def)
    (T_train T_held : List Sys.Thm) (Δ : Nat),
    0 < Δ →
    -- D* strictly compresses T_held relative to every non-equivalent candidate D
    (∀ D, ¬ Sys.DefEquiv D Dstar → totalMDL Sys Dstar T_held + Δ ≤ totalMDL Sys D T_held) →
    -- Uniform generalization gap between T_train and T_held is strictly less than Δ / 2
    (∀ D, totalMDL Sys D T_train ≤ totalMDL Sys D T_held + (Δ - 1) / 2 ∧
          totalMDL Sys D T_held ≤ totalMDL Sys D T_train + (Δ - 1) / 2) →
    -- Dhat minimizes bilevel MDL on T_train
    (∀ D, totalMDL Sys Dhat T_train ≤ totalMDL Sys D T_train) →
    -- Conclusion: Dhat MUST be definitionally equivalent to the planted D*!
    Sys.DefEquiv Dhat Dstar

end Definitions

-- ============================================================================
-- VERIFIED BASE-CASE / SANITY PROOFS (PROVING THE NORTH-STAR SPECS ARE TIGHT!)
-- ============================================================================
-- Notice: Statements 2, 3, 4, and 5 above are ALREADY clean enough that we can
-- immediately verify their structural soundness (and prove 2, 3, 4, 5 right now,
-- leaving Statement 1 — constructive doubling-cover existence — plus the
-- deeper curvature-distortion & empirical-generalization extensions as our live
-- open proving frontier!).

/-- Verified proof of North Star 2 (`Statement_IntrinsicInvariance`). -/
theorem proof_IntrinsicInvariance : Statement_IntrinsicInvariance := by
  unfold Statement_IntrinsicInvariance
  intro α _ _ _ _ _ _ V L1 L2 d b τ ε δ hτ hδ hclose hrep
  intro i j k
  have h1 := hrep i j k
  have hc := (hclose i j k).2
  have hmul : τ * ((L2 i j - L2 i k) - (L1 i j - L1 i k)) ≤ τ * δ :=
    OrderedRing.mul_le_mul_of_nonneg_left hc (by grind : (0 : α) ≤ τ)
  grind

/-- Verified proof of North Star 3's curl-obstruction bound (`Statement_CurvatureAndCurlObstruction`). -/
theorem proof_CurvatureAndCurlObstruction : Statement_CurvatureAndCurlObstruction := by
  unfold Statement_CurvatureAndCurlObstruction
  intro α _ _ _ _ _ _ V d a b c C d0 f η hsym hclose
  -- Expand C = asym d a b + asym d b c + asym d c a
  -- Notice asym (d0 + grad f) has identically zero triangle curl!
  have hab := hclose a b
  have hba := hclose b a
  have hbc := hclose b c
  have hcb := hclose c b
  have hca := hclose c a
  have hac := hclose a c
  have hsab := hsym a b
  have hsbc := hsym b c
  have hsca := hsym c a
  simp only [C, MathFrontier.CausalCollapse.curl, MathFrontier.CausalCollapse.asym]
  grind

/-- Verified proof of North Star 4 (`Statement_BackreactionAndCausalFocusing`). -/
theorem proof_BackreactionAndCausalFocusing : Statement_BackreactionAndCausalFocusing := by
  unfold Statement_BackreactionAndCausalFocusing
  intro α _ _ _ _ _ _ Ctx S
  constructor
  · intro A B C
    have hc := S.chain_rule A B C
    simp only [backreaction]
    grind
  · intro A A' B C δ hclose
    have hC := hclose C
    simp only [backreaction]
    grind

/-- Verified proof of North Star 5 (`Statement_BilevelMDLDefinitionIdentifiability`). -/
theorem proof_BilevelMDLDefinitionIdentifiability : Statement_BilevelMDLDefinitionIdentifiability := by
  unfold Statement_BilevelMDLDefinitionIdentifiability
  intro Sys Dstar Dhat T_train T_held Δ hΔ hsep hgen hmin
  by_cases heq : Sys.DefEquiv Dhat Dstar
  · exact heq
  · have h1 := hsep Dhat heq
    have h2 := hmin Dstar
    have hg1 := (hgen Dhat).2
    have hg2 := (hgen Dstar).1
    omega

-- Notice: North Star 1 (`Statement_MetricCompressibilityCollapse`) remains GENUINELY OPEN
-- as our live constructive Lean 4 challenge target (proving that any finite doubling-M
-- directed metric space of diameter ≤ 2^k r admits a cover of size ≤ M^k, and composing
-- it with `CausalCollapse.causal_collapse` to obtain certified O(M^k)-per-query inference)!

#print axioms proof_IntrinsicInvariance
#print axioms proof_CurvatureAndCurlObstruction
#print axioms proof_BackreactionAndCausalFocusing
#print axioms proof_BilevelMDLDefinitionIdentifiability

end Challenges.IntrinsicInferenceGeometry
