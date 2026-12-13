/-
  MathFrontier.MetricRoutingDuality
  ==================================
  The unifying dual principle behind Family 001 (primal Bellman-Ford shortest-path
  closure for directed metric repair) and Family 002 (all Zhou-copositive metric
  upper bounds for Möbius ladders, odd prisms, bridge-glued spindles, and circulants).

  **Master Metric-Routing Collapse Theorem (`metric_routing_collapse`):**
  Let `d` be any pseudometric on `0, …, n - 1` satisfying Zhou's quadratic copositive
  mass bound `c`. Suppose a finite nonnegative family of Zhou mass tests `(a_r, β_r)`
  induces symmetric pair density `Q` and a finite nonnegative multicommodity path
  routing `F` (each route `(w, u, path)` with `w ≥ 0` routing weight `w` from `u`
  to `walkEnd u path`) dominates a target graph weight matrix `W` pointwise:

      ∀ u v < n,   W u v ≤ Q u v + demand(F, u, v) - load(F, u, v).

  Then unconditionally:

      ∑_{u, v < n} W u v * d u v ≤ (∑_r β_r) * c.

  Thus every linear Zhou-plus-triangle graph tensor upper bound reduces to finding
  a multicommodity flow routing deficit edges onto spare mass-covered pairs.

  Core Lean 4.35.0 only (no Mathlib), over any linearly ordered field `α`.
  Zero `sorry`, zero `native_decide`, standard Lean axioms only.
-/

import MathFrontier.InfiniteGraphTensors

namespace MathFrontier.MetricRoutingDuality

open Lean Grind
open MathFrontier.InfiniteGraphTensors

/-- Endpoint of a walk starting at `s` and following vertices `vs`. -/
def walkEndNat : Nat → List Nat → Nat
  | s, [] => s
  | _, v :: rest => walkEndNat v rest

/-- All vertices on a walk lie below `n`. -/
def walkInBounds (n : Nat) : Nat → List Nat → Prop
  | s, [] => s < n
  | s, v :: rest => s < n ∧ walkInBounds n v rest

theorem walkEndNat_lt {n : Nat} : ∀ (s : Nat) (vs : List Nat),
    walkInBounds n s vs → walkEndNat s vs < n
  | _, [], h => h
  | _, v :: rest, h => walkEndNat_lt v rest h.2

/-- Cost of a walk under distance table `d`. -/
def walkDist {α : Type} [Zero α] [Add α] (d : Nat → Nat → α) : Nat → List Nat → α
  | _, [] => 0
  | s, v :: rest => d s v + walkDist d v rest

/-- Edge indicator count of directed pair `(x, y)` along walk `(s, vs)`. -/
def walkEdgeLoad {α : Type} [Zero α] [One α] [Add α] (x y : Nat) : Nat → List Nat → α
  | _, [] => 0
  | s, v :: rest => (if s = x ∧ v = y then 1 else 0) + walkEdgeLoad x y v rest

/-- A single multicommodity route: weight `w ≥ 0`, start `u`, vertex list `path`. -/
structure Route (α : Type) where
  weight : α
  start : Nat
  path : List Nat

/-- A single weighted Zhou mass test: multiplier `β ≥ 0` and mass vector `a ≥ 0`. -/
structure MassTest (α : Type) where
  beta : α
  mass : Nat → α

section MasterTheorem

variable {α : Type} [Field α] [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [OrderedRing α]

/-- Nonnegativity of pseudometric distances: `0 = d u u ≤ d u v + d v u = 2 d u v`. -/
theorem pseudometric_nonneg {n : Nat} {d : Nat → Nat → α} (hd : IsPseudometric n d)
    {u v : Nat} (hu : u < n) (hv : v < n) : (0 : α) ≤ d u v := by
  have h1 := hd.tri u v u hu hv hu
  rw [hd.self u hu, hd.symm v u hv hu] at h1
  grind

/-- Multi-hop triangle inequality along any in-bounds walk. -/
theorem walk_tri_le {n : Nat} {d : Nat → Nat → α} (hd : IsPseudometric n d) :
    ∀ {s : Nat} {vs : List Nat}, walkInBounds n s vs →
      d s (walkEndNat s vs) ≤ walkDist d s vs
  | s, [], hs => by
    simp only [walkEndNat, walkDist, hd.self s hs]
    exact Std.IsPreorder.le_refl 0
  | s, v :: rest, h => by
    simp only [walkEndNat, walkDist]
    have ih := walk_tri_le hd h.2
    have hv : v < n := by
      cases rest with
      | nil => exact h.2
      | cons _ _ => exact h.2.1
    have hend : walkEndNat v rest < n := walkEndNat_lt v rest h.2
    have htri := hd.tri s v (walkEndNat v rest) h.1 hv hend
    grind

/-- Pointwise evaluation of a single delta `(if u = a ∧ v = b then 1 else 0)` summed over `u, v < n`. -/
theorem sumTo_pair_delta (n a b : Nat) (ha : a < n) (hb : b < n) (f : Nat → Nat → α) :
    sumTo n (fun u => sumTo n (fun v => (if u = a ∧ v = b then (1 : α) else 0) * f u v)) = f a b := by
  have hrow : ∀ (m x : Nat) (g : Nat → α), x < m →
      sumTo m (fun i => (if i = x then (1 : α) else 0) * g i) = g x := by
    intro m
    induction m with
    | zero => intro x _ hx; omega
    | succ m ih =>
      intro x g hx
      simp only [sumTo_succ]
      by_cases hxm : x = m
      · subst hxm
        have hzero : sumTo x (fun i => (if i = x then (1 : α) else 0) * g i) = 0 := by
          rw [sumTo_congr (g := fun _ => (0 : α)) (fun i hi => by
            have : i ≠ x := by omega
            simp [this]; grind), sumTo_const]; grind
        simp [hzero]; grind
      · have hxlt : x < m := by omega
        have hmne : m ≠ x := fun h => hxm h.symm
        rw [ih x g hxlt]
        simp [hmne]; grind
  have hinner : ∀ u, u < n →
      sumTo n (fun v => (if u = a ∧ v = b then (1 : α) else 0) * f u v) =
        (if u = a then (1 : α) else 0) * f u b := by
    intro u _
    by_cases hua : u = a
    · subst hua
      have h1 : sumTo n (fun v => (if u = u ∧ v = b then (1 : α) else 0) * f u v) =
          sumTo n (fun v => (if v = b then (1 : α) else 0) * f u v) :=
        sumTo_congr (fun v _ => by simp)
      rw [h1, hrow n b (fun v => f u v) hb]
      simp; grind
    · have hzero : sumTo n (fun v => (if u = a ∧ v = b then (1 : α) else 0) * f u v) = 0 := by
        rw [sumTo_congr (g := fun _ => (0 : α)) (fun v _ => by simp [hua]; grind), sumTo_const]; grind
      rw [hzero]; simp [hua]; grind
  rw [sumTo_congr hinner]
  exact hrow n a (fun u => f u b) ha

/-- Summing `walkEdgeLoad u v s vs * d u v` over `u, v < n` recovers `walkDist d s vs`. -/
theorem sumTo_walkEdgeLoad {n : Nat} (d : Nat → Nat → α) :
    ∀ {s : Nat} {vs : List Nat}, walkInBounds n s vs →
      sumTo n (fun u => sumTo n (fun v => walkEdgeLoad u v s vs * d u v)) = walkDist d s vs
  | _, [], _ => by
    simp only [walkEdgeLoad, walkDist]
    rw [sumTo_congr (g := fun _ => (0 : α)) (fun u _ => by
      rw [sumTo_congr (g := fun _ => (0 : α)) (fun v _ => by grind), sumTo_const]; grind),
      sumTo_const]; grind
  | s, v :: rest, h => by
    simp only [walkEdgeLoad, walkDist]
    have hv : v < n := by
      cases rest with
      | nil => exact h.2
      | cons _ _ => exact h.2.1
    have hsplit : sumTo n (fun u => sumTo n (fun w =>
        ((if s = u ∧ v = w then (1 : α) else 0) + walkEdgeLoad u w v rest) * d u w)) =
        sumTo n (fun u => sumTo n (fun w => (if u = s ∧ w = v then (1 : α) else 0) * d u w)) +
        sumTo n (fun u => sumTo n (fun w => walkEdgeLoad u w v rest * d u w)) := by
      rw [← sumTo_add]
      apply sumTo_congr
      intro u _
      rw [← sumTo_add]
      apply sumTo_congr
      intro w _
      split <;> split <;> grind
    rw [hsplit, sumTo_pair_delta n s v h.1 hv d, sumTo_walkEdgeLoad d h.2]

/-- Total routed demand minus load across a finite list of routes. -/
def routingNet (routes : List (Route α)) (u v : Nat) : α :=
  match routes with
  | [] => 0
  | r :: rest =>
      r.weight * ((if u = r.start ∧ v = walkEndNat r.start r.path then 1 else 0) -
        walkEdgeLoad u v r.start r.path) + routingNet rest u v

/-- Every nonnegative in-bounds multicommodity routing has nonpositive net metric pairing. -/
theorem routingNet_nonpos {n : Nat} {d : Nat → Nat → α} (hd : IsPseudometric n d) :
    ∀ (routes : List (Route α)),
      (∀ r ∈ routes, 0 ≤ r.weight ∧ walkInBounds n r.start r.path) →
      sumTo n (fun u => sumTo n (fun v => routingNet routes u v * d u v)) ≤ 0
  | [], _ => by
    simp only [routingNet]
    rw [sumTo_congr (g := fun _ => (0 : α)) (fun u _ => by
      rw [sumTo_congr (g := fun _ => (0 : α)) (fun v _ => by grind), sumTo_const]; grind),
      sumTo_const]; grind
  | r :: rest, hr => by
    have hr0 := hr r (List.mem_cons_self)
    have hrest := routingNet_nonpos hd rest (fun x hx => hr x (List.mem_cons_of_mem r hx))
    have hsplit : sumTo n (fun u => sumTo n (fun v => routingNet (r :: rest) u v * d u v)) =
        r.weight * (d r.start (walkEndNat r.start r.path) - walkDist d r.start r.path) +
        sumTo n (fun u => sumTo n (fun v => routingNet rest u v * d u v)) := by
      have h1 : sumTo n (fun u => sumTo n (fun v => routingNet (r :: rest) u v * d u v)) =
          sumTo n (fun u => sumTo n (fun v =>
            r.weight * ((if u = r.start ∧ v = walkEndNat r.start r.path then (1 : α) else 0) * d u v) +
            (- r.weight) * (walkEdgeLoad u v r.start r.path * d u v))) +
          sumTo n (fun u => sumTo n (fun v => routingNet rest u v * d u v)) := by
        rw [← sumTo_add]
        apply sumTo_congr
        intro u _
        rw [← sumTo_add]
        apply sumTo_congr
        intro v _
        simp only [routingNet]
        grind
      rw [h1]
      congr 1
      have h2 : sumTo n (fun u => sumTo n (fun v =>
            r.weight * ((if u = r.start ∧ v = walkEndNat r.start r.path then (1 : α) else 0) * d u v) +
            (- r.weight) * (walkEdgeLoad u v r.start r.path * d u v))) =
          r.weight * sumTo n (fun u => sumTo n (fun v =>
            (if u = r.start ∧ v = walkEndNat r.start r.path then (1 : α) else 0) * d u v)) +
          (- r.weight) * sumTo n (fun u => sumTo n (fun v => walkEdgeLoad u v r.start r.path * d u v)) := by
        have ha : sumTo n (fun u => sumTo n (fun v =>
              r.weight * ((if u = r.start ∧ v = walkEndNat r.start r.path then (1 : α) else 0) * d u v) +
              (- r.weight) * (walkEdgeLoad u v r.start r.path * d u v))) =
            sumTo n (fun u =>
              r.weight * sumTo n (fun v => (if u = r.start ∧ v = walkEndNat r.start r.path then (1 : α) else 0) * d u v) +
              (- r.weight) * sumTo n (fun v => walkEdgeLoad u v r.start r.path * d u v)) :=
          sumTo_congr (fun u _ => by rw [sumTo_add, sumTo_mul_left, sumTo_mul_left])
        rw [ha, sumTo_add, sumTo_mul_left, sumTo_mul_left]
      rw [h2]
      have hstart : r.start < n := by
        cases hpath : r.path with
        | nil => rw [hpath] at hr0; exact hr0.2
        | cons _ _ => rw [hpath] at hr0; exact hr0.2.1
      have hend : walkEndNat r.start r.path < n := walkEndNat_lt r.start r.path hr0.2
      rw [sumTo_pair_delta n r.start (walkEndNat r.start r.path) hstart hend d,
          sumTo_walkEdgeLoad d hr0.2]
      grind
    rw [hsplit]
    have htri : d r.start (walkEndNat r.start r.path) - walkDist d r.start r.path ≤ 0 := by
      have ht := walk_tri_le hd hr0.2
      grind
    have hmul : r.weight * (d r.start (walkEndNat r.start r.path) - walkDist d r.start r.path) ≤ r.weight * 0 :=
      OrderedRing.mul_le_mul_of_nonneg_left htri hr0.1
    grind

/-- Combined quadratic pair density induced by a finite family of Zhou mass tests. -/
def massDensity (n : Nat) (tests : List (MassTest α)) (u v : Nat) : α :=
  match tests with
  | [] => 0
  | t :: rest =>
      let s := sumTo n t.mass
      (2 * t.beta) * (t.mass u * t.mass v) / (s * s) + massDensity n rest u v

/-- Total Zhou mass budget `∑_r β_r`. -/
def massBudget (tests : List (MassTest α)) : α :=
  match tests with
  | [] => 0
  | t :: rest => t.beta + massBudget rest

/-- Every nonnegative family of Zhou mass tests bounds its induced density pairing by `massBudget * c`. -/
theorem massDensity_bound {n : Nat} {d : Nat → Nat → α} {c : α}
    (hz : ZhouBound n d c) :
    ∀ (tests : List (MassTest α)),
      (∀ t ∈ tests, 0 ≤ t.beta ∧ (∀ i, i < n → 0 ≤ t.mass i) ∧ 0 < sumTo n t.mass) →
      sumTo n (fun u => sumTo n (fun v => massDensity n tests u v * d u v)) ≤ massBudget tests * c
  | [], _ => by
    simp only [massDensity, massBudget]
    rw [sumTo_congr (g := fun _ => (0 : α)) (fun u _ => by
      rw [sumTo_congr (g := fun _ => (0 : α)) (fun v _ => by grind), sumTo_const]; grind),
      sumTo_const]; grind
  | t :: rest, ht => by
    have ht0 := ht t (List.mem_cons_self)
    have hrest := massDensity_bound hz rest (fun x hx => ht x (List.mem_cons_of_mem t hx))
    let s := sumTo n t.mass
    have hs_pos : (0 : α) < s := ht0.2.2
    have hss_pos : (0 : α) < s * s := OrderedRing.mul_pos hs_pos hs_pos
    have hzhou : 2 * sumTo n (fun u => sumTo n (fun v => t.mass u * t.mass v * d u v)) ≤ s * s * c :=
      hz t.mass ht0.2.1
    -- Divide by s * s > 0 and scale by t.beta ≥ 0
    have hsingle : sumTo n (fun u => sumTo n (fun v => ((2 * t.beta) * (t.mass u * t.mass v) / (s * s)) * d u v)) ≤
        t.beta * c := by
      have hfactor : sumTo n (fun u => sumTo n (fun v => ((2 * t.beta) * (t.mass u * t.mass v) / (s * s)) * d u v)) =
          (t.beta / (s * s)) * (2 * sumTo n (fun u => sumTo n (fun v => t.mass u * t.mass v * d u v))) := by
        have h1 : sumTo n (fun u => sumTo n (fun v => ((2 * t.beta) * (t.mass u * t.mass v) / (s * s)) * d u v)) =
            sumTo n (fun u => sumTo n (fun v => ((2 * t.beta) / (s * s)) * (t.mass u * t.mass v * d u v))) :=
          sumTo_congr (fun u _ => sumTo_congr (fun v _ => by grind))
        rw [h1]
        have h2 : sumTo n (fun u => sumTo n (fun v => ((2 * t.beta) / (s * s)) * (t.mass u * t.mass v * d u v))) =
            ((2 * t.beta) / (s * s)) * sumTo n (fun u => sumTo n (fun v => t.mass u * t.mass v * d u v)) := by
          rw [sumTo_congr (fun u _ => sumTo_mul_left n ((2 * t.beta) / (s * s)) (fun v => t.mass u * t.mass v * d u v)), sumTo_mul_left]
        rw [h2]; grind
      rw [hfactor]
      have hscale_mul : (s * s) * ((t.beta / (s * s)) * (2 * sumTo n (fun u => sumTo n (fun v => t.mass u * t.mass v * d u v)))) ≤
          (s * s) * (t.beta * c) := by
        have hsne : s * s ≠ 0 := by grind
        have hL : (s * s) * ((t.beta / (s * s)) * (2 * sumTo n (fun u => sumTo n (fun v => t.mass u * t.mass v * d u v)))) =
            t.beta * (2 * sumTo n (fun u => sumTo n (fun v => t.mass u * t.mass v * d u v))) := by grind
        have hR : (s * s) * (t.beta * c) = t.beta * (s * s * c) := by grind
        rw [hL, hR]
        exact OrderedRing.mul_le_mul_of_nonneg_left hzhou ht0.1
      exact le_of_mul_le_mul_pos_left hss_pos hscale_mul
    have hsplit : sumTo n (fun u => sumTo n (fun v => massDensity n (t :: rest) u v * d u v)) =
        sumTo n (fun u => sumTo n (fun v => ((2 * t.beta) * (t.mass u * t.mass v) / (s * s)) * d u v)) +
        sumTo n (fun u => sumTo n (fun v => massDensity n rest u v * d u v)) := by
      rw [← sumTo_add]
      apply sumTo_congr
      intro u _
      rw [← sumTo_add]
      apply sumTo_congr
      intro v _
      simp only [massDensity]
      grind
    rw [hsplit]
    simp only [massBudget]
    have hadd := add_le_add_ring hsingle hrest
    grind

/--
**Master Theorem (Metric-Routing Collapse).**
For ANY weighted graph `W` on `0, …, n - 1`, ANY nonnegative Zhou mass-test family
`tests`, and ANY nonnegative in-bounds multicommodity path routing `routes`:
if `W` is pointwise dominated by `massDensity + routingNet`, then for EVERY
pseudometric `d` obeying Zhou's copositive mass bound `c`,

    ∑_{u, v < n} W u v * d u v ≤ (∑_r β_r) * c.

Every linear Zhou-plus-triangle upper bound (including all Möbius ladders M_{4k},
all odd prisms C_{2k+1} □ K_2, all bridge-glued K_{2k}^- spindles, Moser spindle,
circulants C_9(1,2) and C_8(1,2), Chvátal, and Grötzsch) is an instance of this
single primal-dual collapse theorem.
-/
theorem metric_routing_collapse {n : Nat} {d : Nat → Nat → α} {c : α}
    (hd : IsPseudometric n d) (hz : ZhouBound n d c)
    (W : Nat → Nat → α)
    (tests : List (MassTest α))
    (routes : List (Route α))
    (ht : ∀ t ∈ tests, 0 ≤ t.beta ∧ (∀ i, i < n → 0 ≤ t.mass i) ∧ 0 < sumTo n t.mass)
    (hr : ∀ r ∈ routes, 0 ≤ r.weight ∧ walkInBounds n r.start r.path)
    (hdom : ∀ u v, u < n → v < n → W u v ≤ massDensity n tests u v + routingNet routes u v) :
    sumTo n (fun u => sumTo n (fun v => W u v * d u v)) ≤ massBudget tests * c := by
  have h1 : sumTo n (fun u => sumTo n (fun v => W u v * d u v)) ≤
      sumTo n (fun u => sumTo n (fun v => (massDensity n tests u v + routingNet routes u v) * d u v)) := by
    apply sumTo_le_sumTo
    intro u hu
    apply sumTo_le_sumTo
    intro v hv
    have hnn := pseudometric_nonneg hd hu hv
    exact OrderedRing.mul_le_mul_of_nonneg_right (hdom u v hu hv) hnn
  have h2 : sumTo n (fun u => sumTo n (fun v => (massDensity n tests u v + routingNet routes u v) * d u v)) =
      sumTo n (fun u => sumTo n (fun v => massDensity n tests u v * d u v)) +
      sumTo n (fun u => sumTo n (fun v => routingNet routes u v * d u v)) := by
    rw [← sumTo_add]
    apply sumTo_congr
    intro u _
    rw [← sumTo_add]
    apply sumTo_congr
    intro v _
    grind
  have hmass := massDensity_bound hz tests ht
  have hroute := routingNet_nonpos hd routes hr
  rw [h2] at h1
  have hsum := add_le_add_ring hmass hroute
  have htot := Std.IsPreorder.le_trans _ _ _ h1 hsum
  grind

end MasterTheorem

#print axioms walk_tri_le
#print axioms routingNet_nonpos
#print axioms massDensity_bound
#print axioms metric_routing_collapse

end MathFrontier.MetricRoutingDuality
