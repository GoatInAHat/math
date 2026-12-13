/-
  CausalCollapse
  ==============
  Zero-dependency Lean 4.35.0 (core only, no Mathlib) formalization, over an arbitrary
  linearly ordered field, of one bridge between the symmetric and the directed halves of
  the repository.

  Part A (Hodge–Helmholtz split of a directed kernel `d : V → V → α`):
    * `hodge_split`            d = symmetric part + gradient of a potential + triangle curl
                               (pointed gauge at a base vertex `b`; no finiteness needed).
    * `exact_iff_cycles`       a table is a gradient  ⟺  it has zero circulation around
                               every closed walk.
    * `exact_iff_curl_free`    a table is a gradient  ⟺  every triangle curl vanishes.
    * `randers_iff_zero_circulation`, `randers_iff_curl_free`
                               d = (symmetric) + (f y - f x)  ⟺  zero circulation  ⟺  zero curl.
                               The first is the converse of Family 001's
                               `randers_cycle_circulation_zero`.
    * `symmetric_slice_iff`    d symmetric  ⟺  zero curl and zero potential.
    * `green_identity`, `grad_orthogonal_divfree`
                               ⟨grad f, H⟩ = -2 ⟨f, div H⟩ for skew H; gradients are orthogonal
                               to divergence-free fields.
    * `coulomb_split`, `coulomb_curl_divfree`
                               the division-free orthogonal (HodgeRank) form
                               N · A = grad(-div A) + curl*(curl A), with the second part
                               divergence-free.

  Part B (distortion-to-compression collapse):
    * `collapse_scaled`        repair distortion ε at temperature τ plus a two-sided radius-r
                               key cover gives compression error 2·τ·ε + 2·r in τ-scaled logits.
    * `cover_of_split`         a symmetric-part cover of radius r₀ plus an asymmetry bound 2ρ
                               is a two-sided directed cover of radius r₀ + ρ.
    * `causal_collapse`        the composition: error 2·τ·ε + 2·(r₀ + ρ).
    * `normalized_ratio_of_cross_ratio`
                               exponential-free transfer from cross-ratio bounds to
                               normalized (softmax-type) weights.

  Verification standard: zero `sorry`, zero `native_decide`, standard Lean axioms only.
-/

namespace MathFrontier.CausalCollapse

open Lean.Grind

universe u v

variable {α : Type u} [Field α] [LE α] [LT α] [Std.LawfulOrderLT α] [Std.IsLinearOrder α]
  [OrderedRing α]
variable {V : Type v}

-- ============================================================================
-- PRIMITIVES
-- ============================================================================

/-- Symmetric part of a directed kernel. -/
def symm (d : V → V → α) (i j : V) : α := (d i j + d j i) / 2

/-- Skew-asymmetry table `A i j = d i j - d j i` (the integrand of Family 001's
`walkCirculation`). -/
def asym (d : V → V → α) (i j : V) : α := d i j - d j i

/-- Gradient (exact 1-form) of a vertex potential. -/
def grad (f : V → α) (i j : V) : α := f j - f i

/-- Triangle curl of an edge table. -/
def curl (A : V → V → α) (i j k : V) : α := A i j + A j k + A k i

/-- Circulation of an edge table along the walk `s, v₁, v₂, …`. -/
def circ (A : V → V → α) : V → List V → α
  | _, [] => 0
  | s, v :: rest => A s v + circ A v rest

/-- Endpoint of the walk `s, v₁, v₂, …`. -/
def walkEnd : V → List V → V
  | s, [] => s
  | _, v :: rest => walkEnd v rest

/-- Finite sum of `g` over a list of vertices. -/
def sumL : List V → (V → α) → α
  | [], _ => 0
  | x :: xs, g => g x + sumL xs g

-- ============================================================================
-- PART A: HODGE–HELMHOLTZ SPLIT
-- ============================================================================

/--
**Three-way split (pointed gauge).** For every base vertex `b`, a directed kernel is the sum of
its symmetric part, the gradient of the potential `x ↦ asym d b x / 2`, and half the triangle
curl through `b`. The symmetric part is symmetric, the curl part is skew, and the curl part
vanishes on every edge leaving `b`.
-/
theorem hodge_split (d : V → V → α) (b : V) :
    (∀ i j, d i j = symm d i j + grad (fun x => asym d b x / 2) i j + curl (asym d) b i j / 2)
    ∧ (∀ i j, symm d i j = symm d j i)
    ∧ (∀ i j, curl (asym d) b j i / 2 = -(curl (asym d) b i j / 2))
    ∧ (∀ j, curl (asym d) b b j / 2 = 0) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i j; simp only [symm, asym, grad, curl]; grind
  · intro i j; simp only [symm]; grind
  · intro i j; simp only [asym, curl]; grind
  · intro j; simp only [asym, curl]; grind

omit [LE α] [LT α] [Std.LawfulOrderLT α] [Std.IsLinearOrder α] [OrderedRing α] in
/-- The circulation of a gradient telescopes to the potential difference of the endpoints. -/
theorem circ_grad (f : V → α) (s : V) (vs : List V) :
    circ (grad f) s vs = f (walkEnd s vs) - f s := by
  induction vs generalizing s with
  | nil => simp only [circ, walkEnd]; grind
  | cons v rest ih => simp only [circ, walkEnd, ih, grad]; grind

/--
**Exact ⟺ zero circulation.** An edge table is the gradient of a vertex potential exactly when
its circulation around every closed walk vanishes. No skew-symmetry hypothesis is needed: it is
forced by the closed walks of length two.
-/
theorem exact_iff_cycles (A : V → V → α) (b : V) :
    (∃ f : V → α, ∀ i j, A i j = f j - f i)
      ↔ (∀ s vs, walkEnd s vs = s → circ A s vs = 0) := by
  constructor
  · rintro ⟨f, hf⟩ s vs hclosed
    have hA : A = grad f := funext fun i => funext fun j => hf i j
    rw [hA, circ_grad, hclosed]; grind
  · intro h
    refine ⟨fun x => A b x, ?_⟩
    intro i j
    have h2 : circ A j [b, j] = 0 := h j [b, j] rfl
    have h3 : circ A b [i, j, b] = 0 := h b [i, j, b] rfl
    simp only [circ] at h2 h3
    grind

/--
**Exact ⟺ curl-free.** An edge table is the gradient of a vertex potential exactly when all of
its triangle curls vanish.
-/
theorem exact_iff_curl_free (A : V → V → α) (b : V) :
    (∃ f : V → α, ∀ i j, A i j = f j - f i) ↔ (∀ i j k, curl A i j k = 0) := by
  constructor
  · rintro ⟨f, hf⟩ i j k
    simp only [curl, hf]; grind
  · intro h
    refine ⟨fun x => A b x, ?_⟩
    intro i j
    have hbb : curl A b b b = 0 := h b b b
    have hjb : curl A j b b = 0 := h j b b
    have hbij : curl A b i j = 0 := h b i j
    simp only [curl] at hbb hjb hbij
    grind

/-- A directed kernel is a Randers gauge exactly when its asymmetry table is a gradient. -/
theorem randers_iff_exact (d : V → V → α) :
    (∃ (d0 : V → V → α) (f : V → α),
        (∀ x y, d0 x y = d0 y x) ∧ ∀ x y, d x y = d0 x y + f y - f x)
      ↔ (∃ g : V → α, ∀ i j, asym d i j = g j - g i) := by
  constructor
  · rintro ⟨d0, f, hsym, hd⟩
    refine ⟨fun x => f x + f x, ?_⟩
    intro i j
    have h1 := hd i j
    have h2 := hd j i
    have h3 := hsym i j
    simp only [asym]; grind
  · rintro ⟨g, hg⟩
    refine ⟨symm d, fun x => g x / 2, ?_, ?_⟩
    · intro x y; simp only [symm]; grind
    · intro x y
      have h1 := hg x y
      simp only [asym] at h1
      simp only [symm]; grind

/--
**Zero circulation ⟺ Randers potential.** A directed kernel has the form
`d x y = d0 x y + f y - f x` with `d0` symmetric exactly when its antisymmetric circulation
vanishes around every closed walk. The forward direction is Family 001's
`randers_cycle_circulation_zero`; the reverse direction is its converse.
-/
theorem randers_iff_zero_circulation (d : V → V → α) (b : V) :
    (∃ (d0 : V → V → α) (f : V → α),
        (∀ x y, d0 x y = d0 y x) ∧ ∀ x y, d x y = d0 x y + f y - f x)
      ↔ (∀ s vs, walkEnd s vs = s → circ (asym d) s vs = 0) :=
  (randers_iff_exact d).trans (exact_iff_cycles (asym d) b)

/-- **Zero curl ⟺ Randers potential.** -/
theorem randers_iff_curl_free (d : V → V → α) (b : V) :
    (∃ (d0 : V → V → α) (f : V → α),
        (∀ x y, d0 x y = d0 y x) ∧ ∀ x y, d x y = d0 x y + f y - f x)
      ↔ (∀ i j k, curl (asym d) i j k = 0) :=
  (randers_iff_exact d).trans (exact_iff_curl_free (asym d) b)

/--
**Symmetric slice.** A directed kernel is symmetric exactly when its curl vanishes and its
pointed potential `x ↦ asym d b x` vanishes.
-/
theorem symmetric_slice_iff (d : V → V → α) (b : V) :
    (∀ i j, d i j = d j i)
      ↔ ((∀ i j k, curl (asym d) i j k = 0) ∧ (∀ i, asym d b i = 0)) := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · intro i j k
      have h1 := h i j
      have h2 := h j k
      have h3 := h k i
      simp only [curl, asym]; grind
    · intro i
      have h1 := h b i
      simp only [asym]; grind
  · rintro ⟨hc, hp⟩ i j
    have h1 := hc b i j
    have h2 := hp i
    have h3 := hp j
    simp only [curl, asym] at h1 h2 h3
    grind

-- ----------------------------------------------------------------------------
-- Finite sums: orthogonality and the Coulomb (HodgeRank) gauge
-- ----------------------------------------------------------------------------

omit [LE α] [LT α] [Std.LawfulOrderLT α] [Std.IsLinearOrder α] [OrderedRing α] in
theorem sumL_congr (l : List V) {g h : V → α} (H : ∀ x, g x = h x) : sumL l g = sumL l h := by
  have e : g = h := funext H
  rw [e]

omit [LE α] [LT α] [Std.LawfulOrderLT α] [Std.IsLinearOrder α] [OrderedRing α] in
theorem sumL_lin (l : List V) (a c : α) (g h : V → α) :
    sumL l (fun x => a * g x + c * h x) = a * sumL l g + c * sumL l h := by
  induction l with
  | nil => simp only [sumL]; grind
  | cons x xs ih => simp only [sumL, ih]; grind

omit [LE α] [LT α] [Std.LawfulOrderLT α] [Std.IsLinearOrder α] [OrderedRing α] in
theorem sumL_swap (l m : List V) (F : V → V → α) :
    sumL l (fun i => sumL m (fun j => F i j)) = sumL m (fun j => sumL l (fun i => F i j)) := by
  induction l with
  | nil =>
    induction m with
    | nil => rfl
    | cons y ys ih =>
      simp only [sumL] at ih ⊢
      rw [← ih]; grind
  | cons x xs ih =>
    have e : ∀ j, F x j + sumL xs (fun i => F i j)
        = 1 * F x j + 1 * sumL xs (fun i => F i j) := by
      intro j; grind
    simp only [sumL, ih]
    rw [sumL_congr m e, sumL_lin m 1 1 (fun j => F x j) (fun j => sumL xs (fun i => F i j))]
    grind

/--
**Discrete Green identity.** For a skew edge field `H`, the inner product of a gradient with `H`
is minus twice the inner product of the potential with the divergence of `H`.
-/
theorem green_identity (l : List V) (f : V → α) (H : V → V → α)
    (hskew : ∀ i j, H j i = -H i j) :
    sumL l (fun i => sumL l (fun j => grad f i j * H i j))
      = -(2 * sumL l (fun i => f i * sumL l (fun j => H i j))) := by
  have inner : ∀ i, sumL l (fun j => grad f i j * H i j)
      = 1 * sumL l (fun j => f j * H i j) + (-1) * (f i * sumL l (fun j => H i j)) := by
    intro i
    have e : ∀ j, grad f i j * H i j = 1 * (f j * H i j) + (-f i) * H i j := by
      intro j; simp only [grad]; grind
    rw [sumL_congr l e, sumL_lin l 1 (-f i) (fun j => f j * H i j) (fun j => H i j)]
    grind
  have col : ∀ j, sumL l (fun i => f j * H i j)
      = (-1) * (f j * sumL l (fun i => H j i)) + 0 * 0 := by
    intro j
    have e : ∀ i, f j * H i j = (-f j) * H j i + 0 * 0 := by
      intro i; have := hskew j i; grind
    rw [sumL_congr l e, sumL_lin l (-f j) 0 (fun i => H j i) (fun _ => 0)]
    grind
  rw [sumL_congr l inner,
    sumL_lin l 1 (-1) (fun i => sumL l (fun j => f j * H i j))
      (fun i => f i * sumL l (fun j => H i j)),
    sumL_swap l l (fun i j => f j * H i j),
    sumL_congr l col,
    sumL_lin l (-1) 0 (fun j => f j * sumL l (fun i => H j i)) (fun _ => 0)]
  grind

/--
**Gradients are orthogonal to divergence-free skew fields.** In particular a divergence-free
field has zero net flux across every cut (take `f` to be the indicator of one side).
-/
theorem grad_orthogonal_divfree (l : List V) (f : V → α) (H : V → V → α)
    (hskew : ∀ i j, H j i = -H i j) (hdiv : ∀ i, sumL l (fun j => H i j) = 0) :
    sumL l (fun i => sumL l (fun j => grad f i j * H i j)) = 0 := by
  have e : ∀ i, f i * sumL l (fun j => H i j) = 0 * 0 + 0 * 0 := by
    intro i; rw [hdiv i]; grind
  rw [green_identity l f H hskew, sumL_congr l e, sumL_lin l 0 0 (fun _ => 0) (fun _ => 0)]
  grind

/-- Row sums of the triangle curl: `Σₖ curl A i j k = N · A i j + div A j - div A i`. -/
theorem sumL_curl (l : List V) (A : V → V → α) (hskew : ∀ i j, A j i = -A i j) (i j : V) :
    sumL l (fun k => curl A i j k)
      = sumL l (fun _ => 1) * A i j + sumL l (fun k => A j k) - sumL l (fun k => A i k) := by
  induction l with
  | nil => simp only [sumL]; grind
  | cons x xs ih =>
    have := hskew i x
    simp only [sumL]; rw [ih]; simp only [curl]; grind

/--
**Coulomb-gauge (HodgeRank) split, division-free.** With `N` the number of vertices in the list
and `div A i = Σₖ A i k`, a skew table satisfies
`N · A = grad(-div A) + curl*(curl A)`, where `curl*(Φ) i j = Σₖ Φ i j k`.
-/
theorem coulomb_split (l : List V) (A : V → V → α) (hskew : ∀ i j, A j i = -A i j) (i j : V) :
    sumL l (fun _ => 1) * A i j
      = grad (fun x => -sumL l (fun k => A x k)) i j + sumL l (fun k => curl A i j k) := by
  rw [sumL_curl l A hskew i j]; simp only [grad]; grind

/-- The total sum of a skew table over a list vanishes. -/
theorem total_skew_zero (l : List V) (A : V → V → α) (hskew : ∀ i j, A j i = -A i j) :
    sumL l (fun j => sumL l (fun k => A j k)) = 0 := by
  have col : ∀ k, sumL l (fun j => A j k) = (-1) * sumL l (fun j => A k j) + 0 * 0 := by
    intro k
    have e : ∀ j, A j k = (-1) * A k j + 0 * 0 := by
      intro j; have := hskew k j; grind
    rw [sumL_congr l e, sumL_lin l (-1) 0 (fun j => A k j) (fun _ => 0)]
    grind
  have hswap := sumL_swap l l (fun j k => A j k)
  rw [sumL_congr l col,
    sumL_lin l (-1) 0 (fun k => sumL l (fun j => A k j)) (fun _ => 0)] at hswap
  grind

/-- The `curl*` part of the Coulomb split is divergence-free. -/
theorem coulomb_curl_divfree (l : List V) (A : V → V → α) (hskew : ∀ i j, A j i = -A i j)
    (i : V) : sumL l (fun j => sumL l (fun k => curl A i j k)) = 0 := by
  have e : ∀ j, sumL l (fun k => curl A i j k)
      = sumL l (fun _ => 1) * A i j
        + 1 * (1 * sumL l (fun k => A j k) + (-sumL l (fun k => A i k)) * 1) := by
    intro j; rw [sumL_curl l A hskew i j]; grind
  rw [sumL_congr l e,
    sumL_lin l (sumL l (fun _ => 1)) 1 (fun j => A i j)
      (fun j => 1 * sumL l (fun k => A j k) + (-sumL l (fun k => A i k)) * 1)]
  have e3 : ∀ j : V, 1 * sumL l (fun k => A j k) + (-sumL l (fun k => A i k)) * 1
      = 1 * sumL l (fun k => A j k) + (-sumL l (fun k => A i k)) * (fun _ => (1 : α)) j := by
    intro j; rfl
  rw [sumL_congr l e3,
    sumL_lin l 1 (-sumL l (fun k => A i k)) (fun j => sumL l (fun k => A j k)) (fun _ => 1),
    total_skew_zero l A hskew]
  grind

-- ============================================================================
-- PART B: DISTORTION-TO-COMPRESSION COLLAPSE
-- ============================================================================

/--
Repair distortion at temperature `τ`: the residual `τ · L i j + d i j - b j` has row
oscillation at most `τ · ε`. At `τ = 1` this is Family 001's `RowOscLe`.
-/
def RepairLe (τ ε : α) (L d : V → V → α) (b : V → α) : Prop :=
  ∀ i j k, (τ * L i j + d i j - b j) - (τ * L i k + d i k - b k) ≤ τ * ε

/-- Two-sided directed cover of radius `r` by a representative map `π`. -/
def CoverLe (r : α) (d : V → V → α) (π : V → V) : Prop :=
  ∀ j, d j (π j) ≤ r ∧ d (π j) j ≤ r

/--
**Collapse, scaled form.** Let `d` satisfy the directed triangle inequality, let the log-kernel
`L` have repair distortion `ε` at temperature `τ` against `d` with column bias `b`, and let `π`
be a two-sided radius-`r` cover of the keys. Replace every key `j` by its representative `π j`
and keep the scalar bias correction `b j - b (π j)`. Then every row difference of the true
kernel differs from the corresponding row difference of the compressed kernel by at most
`2 · τ · ε + 2 · r` in `τ`-scaled units, i.e. by `2 ε + 2 r / τ`.
-/
theorem collapse_scaled (τ ε r : α) (L d : V → V → α) (b : V → α) (π : V → V)
    (htri : ∀ i j k, d i k ≤ d i j + d j k)
    (hrep : RepairLe τ ε L d b) (hcov : CoverLe r d π) (i j k : V) :
    τ * ((L i j - L i k) - (L i (π j) - L i (π k))) - ((b j - b (π j)) - (b k - b (π k)))
      ≤ 2 * (τ * ε) + 2 * r := by
  have r1 := hrep i j (π j)
  have r2 := hrep i (π k) k
  have t1 := htri i j (π j)
  have t2 := htri i (π k) k
  have c1 := (hcov j).1
  have c2 := (hcov k).2
  grind

/--
**Hodge parts control the cover.** A cover of radius `r₀` in the symmetric part together with
an asymmetry bound `|asym d j (π j)| ≤ 2 ρ` is a two-sided directed cover of radius `r₀ + ρ`.
For a Randers gauge the asymmetry is `g (π j) - g j`, so `ρ` is half the oscillation of the
potential inside a cluster; on the symmetric slice `ρ = 0`.
-/
theorem cover_of_split (r₀ ρ : α) (d : V → V → α) (π : V → V)
    (hsym : ∀ j, symm d j (π j) ≤ r₀)
    (hasym : ∀ j, asym d j (π j) ≤ 2 * ρ ∧ -(2 * ρ) ≤ asym d j (π j)) :
    CoverLe (r₀ + ρ) d π := by
  intro j
  have h1 := hsym j
  have h2 := hasym j
  simp only [symm, asym] at h1 h2
  constructor <;> grind

/--
**Causal collapse.** Repair distortion `ε` at temperature `τ`, a symmetric-part cover of
radius `r₀`, and an asymmetry bound `2 ρ` inside clusters compose into the single compression
error `2 · τ · ε + 2 · (r₀ + ρ)` in `τ`-scaled units.
-/
theorem causal_collapse (τ ε r₀ ρ : α) (L d : V → V → α) (b : V → α) (π : V → V)
    (htri : ∀ i j k, d i k ≤ d i j + d j k)
    (hrep : RepairLe τ ε L d b)
    (hsym : ∀ j, symm d j (π j) ≤ r₀)
    (hasym : ∀ j, asym d j (π j) ≤ 2 * ρ ∧ -(2 * ρ) ≤ asym d j (π j)) (i j k : V) :
    τ * ((L i j - L i k) - (L i (π j) - L i (π k))) - ((b j - b (π j)) - (b k - b (π k)))
      ≤ 2 * (τ * ε) + 2 * (r₀ + ρ) :=
  collapse_scaled τ ε (r₀ + ρ) L d b π htri hrep (cover_of_split r₀ ρ d π hsym hasym) i j k

/--
**Normalized weights from cross-ratios.** If positive-type weights `w`, `w'` satisfy the
cross-ratio bound `w j · w' k ≤ c · (w' j · w k)` for all `k`, then the normalized weights
satisfy `w j / Σ w ≤ c · w' j / Σ w'`, stated here cross-multiplied. With `w = exp L` and
`w' = exp L'` the cross-ratio is the exponential of the row-difference error bounded above.
-/
theorem normalized_ratio_of_cross_ratio (l : List V) (w w' : V → α) (c : α) (j : V)
    (h : ∀ k, w j * w' k ≤ c * (w' j * w k)) :
    w j * sumL l w' ≤ c * (w' j * sumL l w) := by
  induction l with
  | nil => simp only [sumL]; grind
  | cons x xs ih =>
    have hx := h x
    simp only [sumL]; grind

end MathFrontier.CausalCollapse

#print axioms MathFrontier.CausalCollapse.hodge_split
#print axioms MathFrontier.CausalCollapse.exact_iff_cycles
#print axioms MathFrontier.CausalCollapse.exact_iff_curl_free
#print axioms MathFrontier.CausalCollapse.randers_iff_zero_circulation
#print axioms MathFrontier.CausalCollapse.randers_iff_curl_free
#print axioms MathFrontier.CausalCollapse.symmetric_slice_iff
#print axioms MathFrontier.CausalCollapse.green_identity
#print axioms MathFrontier.CausalCollapse.grad_orthogonal_divfree
#print axioms MathFrontier.CausalCollapse.coulomb_split
#print axioms MathFrontier.CausalCollapse.coulomb_curl_divfree
#print axioms MathFrontier.CausalCollapse.collapse_scaled
#print axioms MathFrontier.CausalCollapse.cover_of_split
#print axioms MathFrontier.CausalCollapse.causal_collapse
#print axioms MathFrontier.CausalCollapse.normalized_ratio_of_cross_ratio
