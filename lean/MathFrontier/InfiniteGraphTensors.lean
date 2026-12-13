/-
  MathFrontier.InfiniteGraphTensors
  ==================================
  Unconditional, zero-dependency Lean 4.35.0 proofs of exact Zhou-copositive
  metric upper bounds for two infinite families of non-bipartite cubic graphs
  and three benchmark non-bipartite graphs:

    1. Infinite Family 1 (Even Möbius Ladders M_{4k}, k ≥ 1):
         ∑_{e ∈ E(M_{4k})} d(e) ≤ (6k - 2) · c
       (k = 1: K_4 -> 4; k = 2: Wagner graph M_8 -> 10; k = 3: M_12 -> 16; ...).

    2. Infinite Family 2 (Odd Prisms Y_{2k+1} = C_{2k+1} □ K_2, k ≥ 1):
         ∑_{e ∈ E(Y_{2k+1})} d(e) ≤ (6k + 1) · c
       (k = 1: Y_3 -> 7; k = 2: Y_5 -> 13; k = 3: Y_7 -> 19; ...).

    3. Moser Spindle (7 vertices, 11 edges, MaxCut = 8):
         ∑_{e ∈ E(Moser)} d(e) ≤ 8 · c.

    4. Circulant C_9(1, 2) (9 vertices, 18 edges, MaxCut = 12, L_3 = 27/2):
         2 · ∑_{e ∈ E(C_9(1,2))} d(e) ≤ 27 · c.

    5. Circulant C_8(1, 2) (8 vertices, 16 edges, MaxCut = 12):
         ∑_{e ∈ E(C_8(1,2))} d(e) ≤ 12 · c.

  Core Lean 4.35.0 only (no Mathlib), over any linearly ordered field `α`.
  Zero `sorry`, zero `native_decide`, standard Lean axioms only.
-/

namespace MathFrontier.InfiniteGraphTensors

open Lean Grind

/-- Natural number cast into any type with `0`, `1`, `+`. -/
def natA {α : Type} [Zero α] [One α] [Add α] : Nat → α
  | 0 => 0
  | n + 1 => natA n + 1

/-- Finite sum `sumTo n f = f 0 + f 1 + ⋯ + f (n - 1)`. -/
def sumTo {α : Type} [Zero α] [Add α] (n : Nat) (f : Nat → α) : α :=
  match n with
  | 0 => 0
  | m + 1 => sumTo m f + f m

@[simp] theorem sumTo_zero {α : Type} [Zero α] [Add α] (f : Nat → α) : sumTo 0 f = 0 := rfl

@[simp] theorem sumTo_succ {α : Type} [Zero α] [Add α] (n : Nat) (f : Nat → α) :
    sumTo (n + 1) f = sumTo n f + f n := rfl

/-- A pseudometric on vertices `0, 1, …, n - 1`. -/
structure IsPseudometric {α : Type} [Zero α] [Add α] [LE α] (n : Nat) (d : Nat → Nat → α) : Prop where
  self : ∀ u, u < n → d u u = 0
  symm : ∀ u v, u < n → v < n → d u v = d v u
  tri : ∀ u v w, u < n → v < n → w < n → d u w ≤ d u v + d v w

/-- Zhou's quadratic copositive mass bound `c · J - 2 · D ∈ COP_n` in homogeneous form. -/
def ZhouBound {α : Type} [Zero α] [Add α] [Mul α] [OfNat α 2] [LE α]
    (n : Nat) (d : Nat → Nat → α) (c : α) : Prop :=
  ∀ a : Nat → α, (∀ i, i < n → 0 ≤ a i) →
    2 * sumTo n (fun u => sumTo n (fun v => a u * a v * d u v)) ≤ sumTo n a * sumTo n a * c

section SumLemmas

variable {α : Type} [CommRing α] [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [OrderedRing α]

theorem natA_zero : (natA 0 : α) = 0 := rfl
theorem natA_one : (natA 1 : α) = 1 := by simp [natA]; grind
theorem natA_two : (natA 2 : α) = 2 := by simp [natA]; grind
theorem natA_four : (natA 4 : α) = 4 := by simp [natA]; grind

theorem natA_add (a b : Nat) : (natA (a + b) : α) = natA a + natA b := by
  induction b with
  | zero => simp [natA]; grind
  | succ b ih => rw [Nat.add_succ]; simp only [natA, ih]; grind

theorem natA_mul (a b : Nat) : (natA (a * b) : α) = natA a * natA b := by
  induction b with
  | zero => simp [natA]; grind
  | succ b ih => rw [Nat.mul_succ, natA_add, ih]; simp only [natA]; grind

theorem natA_nonneg (n : Nat) : (0 : α) ≤ natA n := by
  induction n with
  | zero => exact Std.IsPreorder.le_refl 0
  | succ n ih => simp only [natA]; grind

theorem natA_pos {n : Nat} (hn : 0 < n) : (0 : α) < natA n := by
  cases n with
  | zero => omega
  | succ m =>
    have h0 : (0 : α) ≤ natA m := natA_nonneg m
    simp only [natA]
    grind

theorem add_le_add_ring {a b c d : α} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d := by grind

theorem le_of_mul_le_mul_pos_left {s x y : α} (hs : (0 : α) < s) (h : s * x ≤ s * y) : x ≤ y := by
  rcases Std.IsLinearOrder.le_total x y with hxy | hyx
  · exact hxy
  · by_cases heq : x = y
    · rw [heq]; exact Std.IsPreorder.le_refl y
    · have hlt : y < x := by grind
      have hmul : s * y < s * x := OrderedRing.mul_lt_mul_of_pos_left hlt hs
      grind

theorem sumTo_congr {n : Nat} {f g : Nat → α} (h : ∀ i, i < n → f i = g i) :
    sumTo n f = sumTo n g := by
  induction n with
  | zero => rfl
  | succ m ih =>
    simp only [sumTo_succ]
    rw [ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h m (Nat.lt_succ_self m)]

theorem sumTo_add (n : Nat) (f g : Nat → α) :
    sumTo n (fun i => f i + g i) = sumTo n f + sumTo n g := by
  induction n with
  | zero => simp; grind
  | succ m ih => simp only [sumTo_succ, ih]; grind

theorem sumTo_mul_left (n : Nat) (k : α) (f : Nat → α) :
    sumTo n (fun i => k * f i) = k * sumTo n f := by
  induction n with
  | zero => simp; grind
  | succ m ih => simp only [sumTo_succ, ih]; grind

theorem sumTo_const (n : Nat) (v : α) :
    sumTo n (fun _ => v) = natA n * v := by
  induction n with
  | zero => simp [natA]; grind
  | succ m ih => simp only [sumTo_succ, ih, natA]; grind

theorem sumTo_le_sumTo {n : Nat} {f g : Nat → α} (h : ∀ i, i < n → f i ≤ g i) :
    sumTo n f ≤ sumTo n g := by
  induction n with
  | zero => exact Std.IsPreorder.le_refl 0
  | succ m ih =>
    simp only [sumTo_succ]
    have h1 := ih (fun i hi => h i (Nat.lt_succ_of_lt hi))
    have h2 := h m (Nat.lt_succ_self m)
    grind

theorem sumTo_split (a b : Nat) (f : Nat → α) :
    sumTo (a + b) f = sumTo a f + sumTo b (fun i => f (a + i)) := by
  induction b with
  | zero => simp; grind
  | succ b ih => rw [Nat.add_succ, sumTo_succ, sumTo_succ, ih]; grind

theorem sumTo_swap (n m : Nat) (f : Nat → Nat → α) :
    sumTo n (fun i => sumTo m (fun j => f i j)) =
      sumTo m (fun j => sumTo n (fun i => f i j)) := by
  induction n with
  | zero =>
    simp only [sumTo_zero]
    induction m with
    | zero => rfl
    | succ m ih => simp only [sumTo_succ, ← ih]; grind
  | succ n ih => simp only [sumTo_succ, ih, ← sumTo_add]

/-- Cyclic shift invariance of `sumTo n` for any shift `s`. -/
theorem sumTo_shift (n s : Nat) (f : Nat → α) (hn : 0 < n) :
    sumTo n (fun i => f ((i + s) % n)) = sumTo n (fun i => f (i % n)) := by
  let r := s % n
  have hr : r < n := Nat.mod_lt s hn
  have hmod : ∀ i, (i + s) % n = (i + r) % n := fun i => by
    simp only [r, Nat.add_mod, Nat.mod_mod]
  rw [sumTo_congr (fun i _ => congrArg f (hmod i))]
  have h1 : sumTo n (fun i => f ((i + r) % n)) =
      sumTo (n - r) (fun i => f ((i + r) % n)) + sumTo r (fun i => f (((n - r) + i + r) % n)) := by
    have hs := sumTo_split (n - r) r (fun i => f ((i + r) % n))
    rw [show (n - r) + r = n by omega] at hs
    exact hs
  have h2 : sumTo n (fun i => f (i % n)) =
      sumTo r (fun i => f (i % n)) + sumTo (n - r) (fun i => f ((r + i) % n)) := by
    have hs := sumTo_split r (n - r) (fun i => f (i % n))
    rw [show r + (n - r) = n by omega] at hs
    exact hs
  rw [h1, h2]
  have hp1 : sumTo (n - r) (fun i => f ((i + r) % n)) = sumTo (n - r) (fun i => f ((r + i) % n)) :=
    sumTo_congr (fun i _ => by rw [Nat.add_comm])
  have hp2 : sumTo r (fun i => f (((n - r) + i + r) % n)) = sumTo r (fun i => f (i % n)) :=
    sumTo_congr (fun i hi => by
      have heq : (n - r) + i + r = i + n := by omega
      rw [heq, Nat.add_mod_right])
  rw [hp1, hp2]
  grind

/-- Direct cyclic shift corollary: `∑_{i<n} f ((i + s) % n) = ∑_{i<n} f i`. -/
theorem sumTo_shift_id (n s : Nat) (f : Nat → α) (hn : 0 < n) :
    sumTo n (fun i => f ((i + s) % n)) = sumTo n f := by
  rw [sumTo_shift n s f hn]
  exact sumTo_congr (fun i hi => by rw [Nat.mod_eq_of_lt hi])

/-- Reversing indices preserves sums. -/
theorem sumTo_rev (n : Nat) (f : Nat → α) :
    sumTo n (fun i => f (n - 1 - i)) = sumTo n f := by
  induction n with
  | zero => rfl
  | succ m ih =>
    have hsplit : sumTo (m + 1) (fun i => f (m - i)) =
        f m + sumTo m (fun i => f (m - 1 - i)) := by
      have h1 := sumTo_split 1 m (fun i => f (m - i))
      have h1' : m + 1 = 1 + m := by omega
      rw [h1'] at *
      rw [h1]
      simp only [sumTo_succ, sumTo_zero]
      have hz : f (m - 0) = f m := by simp
      have htail : sumTo m (fun i => f (m - (1 + i))) = sumTo m (fun i => f (m - 1 - i)) :=
        sumTo_congr (fun i _ => by congr 1; omega)
      rw [hz, htail]
      grind
    rw [show (fun i => f (m + 1 - 1 - i)) = (fun i => f (m - i)) from rfl]
    rw [hsplit, ih, sumTo_succ]
    grind

/-- Uniform Zhou bound: `2 * ∑_{u,v < n} d u v ≤ (natA n)^2 * c`. -/
theorem zhou_uniform {n : Nat} {d : Nat → Nat → α} {c : α} (hz : ZhouBound n d c) :
    2 * sumTo n (fun u => sumTo n (fun v => d u v)) ≤ natA n * natA n * c := by
  have hu := hz (fun _ => 1) (fun _ _ => by grind)
  have h1 : sumTo n (fun _ => (1 : α)) = natA n := by
    rw [sumTo_const]; grind
  have h2 : sumTo n (fun u => sumTo n (fun v => (1 : α) * 1 * d u v)) =
      sumTo n (fun u => sumTo n (fun v => d u v)) :=
    sumTo_congr (fun u _ => sumTo_congr (fun v _ => by grind))
  rw [h1, h2] at hu
  exact hu

/-- Pair Zhou bound: for distinct `u, v < n`, `4 * d u v ≤ 4 * c`. -/
theorem zhou_pair_hom {n : Nat} {d : Nat → Nat → α} {c : α}
    (hd : IsPseudometric n d) (hz : ZhouBound n d c)
    {u v : Nat} (hu : u < n) (hv : v < n) (hne : u ≠ v) :
    4 * d u v ≤ 4 * c := by
  let a : Nat → α := fun i => if i = u ∨ i = v then 1 else 0
  have ha : ∀ i, i < n → 0 ≤ a i := fun i _ => by simp only [a]; split <;> grind
  have hpair := hz a ha
  have hsum_single : ∀ m x, x < m → sumTo m (fun i => if i = x then (1 : α) else 0) = 1 := by
    intro m
    induction m with
    | zero => intro x hx; omega
    | succ m ih =>
      intro x hx
      simp only [sumTo_succ]
      by_cases hxm : x = m
      · subst hxm
        have hzero : sumTo x (fun i => if i = x then (1 : α) else 0) = 0 := by
          rw [sumTo_congr (g := fun _ => (0 : α)) (fun i hi => by
            have : i ≠ x := by omega
            simp [this]), sumTo_const]; grind
        simp [hzero]; grind
      · have hxlt : x < m := by omega
        have hmne : m ≠ x := fun h => hxm h.symm
        rw [ih x hxlt]
        simp [hmne]; grind
  have hsum_a : sumTo n a = 2 := by
    have hsplit_a : ∀ i, i < n →
        a i = (if i = u then (1 : α) else 0) + (if i = v then (1 : α) else 0) := by
      intro i _
      simp only [a]
      by_cases hiu : i = u
      · subst hiu; simp [hne]; grind
      · by_cases hiv : i = v
        · subst hiv; simp [hiu]; grind
        · simp [hiu, hiv]; grind
    rw [sumTo_congr hsplit_a, sumTo_add, hsum_single n u hu, hsum_single n v hv]
    grind
  have hsum_pick : ∀ (f : Nat → α), sumTo n (fun i => a i * f i) = f u + f v := by
    intro f
    have hterm : ∀ m x, x < m → sumTo m (fun i => (if i = x then (1 : α) else 0) * f i) = f x := by
      intro m
      induction m with
      | zero => intro x hx; omega
      | succ m ih =>
        intro x hx
        simp only [sumTo_succ]
        by_cases hxm : x = m
        · subst hxm
          have hzero : sumTo x (fun i => (if i = x then (1 : α) else 0) * f i) = 0 := by
            rw [sumTo_congr (g := fun _ => (0 : α)) (fun i hi => by
              have : i ≠ x := by omega
              simp [this]; grind), sumTo_const]; grind
          simp [hzero]; grind
        · have hxlt : x < m := by omega
          have hmne : m ≠ x := fun h => hxm h.symm
          rw [ih x hxlt]
          simp [hmne]; grind
    have hsp : ∀ i, i < n →
        a i * f i = (if i = u then (1 : α) else 0) * f i + (if i = v then (1 : α) else 0) * f i := by
      intro i _
      simp only [a]
      by_cases hiu : i = u
      · subst hiu; simp [hne]; grind
      · by_cases hiv : i = v
        · subst hiv; simp [hiu]; grind
        · simp [hiu, hiv]; grind
    rw [sumTo_congr hsp, sumTo_add, hterm n u hu, hterm n v hv]
  have hinner : ∀ x, sumTo n (fun y => a x * a y * d x y) = a x * (d x u + d x v) := by
    intro x
    have hre : sumTo n (fun y => a x * a y * d x y) = sumTo n (fun y => a x * (a y * d x y)) :=
      sumTo_congr (fun y _ => by grind)
    rw [hre, sumTo_mul_left, hsum_pick (fun y => d x y)]
  have hdouble : sumTo n (fun x => sumTo n (fun y => a x * a y * d x y)) = 2 * d u v := by
    rw [sumTo_congr (fun x _ => hinner x), hsum_pick (fun x => d x u + d x v)]
    rw [hd.self u hu, hd.self v hv, hd.symm v u hv hu]
    grind
  rw [hdouble, hsum_a] at hpair
  grind

/-- Universal 4-line pairing lemma (for Odd Prisms). -/
theorem pair_chain_bound (A : α) : ∀ (p : Nat) (X : Nat → α),
    (∀ j, j + 1 < p → A ≤ X j + X (j + 1)) →
    (0 < p → A ≤ 2 * X (p - 1)) →
    natA p * A ≤ 2 * sumTo p X
  | 0, _, _, _ => by simp [natA]; grind
  | 1, X, _, hlast => by
    simp only [sumTo_succ, sumTo_zero, natA]
    have h := hlast (by omega)
    grind
  | p + 2, X, hadj, hlast => by
    have hfirst : A ≤ X 0 + X 1 := hadj 0 (by omega)
    have ih := pair_chain_bound A p (fun j => X (j + 2))
      (fun j hj => hadj (j + 2) (by omega))
      (fun hp => by
        have heq : (p - 1) + 2 = p + 2 - 1 := by omega
        rw [heq]; exact hlast (by omega))
    have hsplit : sumTo (p + 2) X = (X 0 + X 1) + sumTo p (fun j => X (j + 2)) := by
      have h := sumTo_split 2 p X
      rw [show p + 2 = 2 + p by omega, h]
      simp only [sumTo_succ, sumTo_zero]
      have hc : sumTo p (fun i => X (2 + i)) = sumTo p (fun i => X (i + 2)) :=
        sumTo_congr (fun i _ => by rw [Nat.add_comm])
      rw [hc]; grind
    rw [hsplit]
    simp only [natA] at ih ⊢
    grind

end SumLemmas

-- ============================================================================
-- INFINITE FAMILY 1: EVERY EVEN MÖBIUS LADDER M_{4k} (k ≥ 1)
-- ============================================================================

section MobiusLadders

variable {α : Type} [Field α] [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [OrderedRing α]

/-- Total edge sum of the Möbius ladder M_{4k}: 4k rim edges + 2k diameters. -/
def mobiusEdgeSum (k : Nat) (d : Nat → Nat → α) : α :=
  sumTo (4 * k) (fun i => d i ((i + 1) % (4 * k))) +
    sumTo (2 * k) (fun i => d i (i + 2 * k))

/--
**Theorem 2.1 (Infinite Family: Every Even Möbius Ladder M_{4k}, k ≥ 1).**
For every `k ≥ 1` and every pseudometric `d` on `4k` vertices obeying Zhou's
copositive mass bound `c`, the sum of distances over all `6k` edges of `M_{4k}`
is at most `(6k - 2) · c = MaxCut(M_{4k}) · c`.
-/
theorem mobius_ladder_bound (k : Nat) (hk : 1 ≤ k) (d : Nat → Nat → α) (c : α)
    (hd : IsPseudometric (4 * k) d) (hz : ZhouBound (4 * k) d c) :
    mobiusEdgeSum k d ≤ natA (6 * k - 2) * c := by
  let n := 4 * k
  have hn : 0 < n := by omega
  let S : Nat → α := fun r => sumTo n (fun i => d i ((i + r) % n))
  let E2k : α := sumTo (2 * k) (fun i => d i (i + 2 * k))
  have hS_symm : ∀ r, r < n → S (n - r) = S r := by
    intro r hr
    simp only [S]
    rw [← sumTo_shift_id n r (fun i => d i ((i + (n - r)) % n)) hn]
    apply sumTo_congr
    intro i hi
    have h1 : (i + r) % n < n := Nat.mod_lt _ hn
    have h2 : (((i + r) % n) + (n - r)) % n = i := by
      have ha : ((i + r) % n + (n - r)) % n = (i + r + (n - r)) % n := by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      rw [ha, show i + r + (n - r) = i + n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hi]
    rw [h2, hd.symm ((i + r) % n) i h1 hi]
  have hS_2k : S (2 * k) = 2 * E2k := by
    simp only [S, E2k]
    have hsp := sumTo_split (2 * k) (2 * k) (fun i => d i ((i + 2 * k) % n))
    rw [show n = 2 * k + 2 * k by omega] at hsp ⊢
    rw [hsp]
    have hp1 : sumTo (2 * k) (fun i => d i ((i + 2 * k) % (2 * k + 2 * k))) =
        sumTo (2 * k) (fun i => d i (i + 2 * k)) :=
      sumTo_congr (fun i hi => by rw [Nat.mod_eq_of_lt (by omega)])
    have hp2 : sumTo (2 * k) (fun i => d (2 * k + i) ((2 * k + i + 2 * k) % (2 * k + 2 * k))) =
        sumTo (2 * k) (fun i => d i (i + 2 * k)) :=
      sumTo_congr (fun i hi => by
        have hmod : (2 * k + i + 2 * k) % (2 * k + 2 * k) = i := by
          rw [show 2 * k + i + 2 * k = i + (2 * k + 2 * k) by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [hmod, hd.symm (2 * k + i) i (by omega) (by omega), Nat.add_comm])
    rw [hp1, hp2]
    grind
  have hdouble : sumTo n (fun u => sumTo n (fun v => d u v)) =
      2 * sumTo (2 * k - 1) (fun r => S (r + 1)) + 2 * E2k := by
    have hreidx : ∀ u, u < n → sumTo n (fun v => d u v) = sumTo n (fun r => d u ((u + r) % n)) := by
      intro u _
      rw [← sumTo_shift_id n u (fun j => d u j) hn]
      exact sumTo_congr (fun r _ => by rw [Nat.add_comm])
    rw [sumTo_congr hreidx, sumTo_swap]
    change sumTo n S = 2 * sumTo (2 * k - 1) (fun r => S (r + 1)) + 2 * E2k
    have h0 : S 0 = 0 := by
      simp only [S]
      rw [sumTo_congr (g := fun _ => (0 : α)) (fun i hi => by
        rw [Nat.add_zero, Nat.mod_eq_of_lt hi, hd.self i hi]), sumTo_const]; grind
    have hsplit1 : sumTo n S = sumTo (2 * k) S + sumTo (2 * k) (fun r => S (2 * k + r)) := by
      conv => lhs; rw [show n = 2 * k + 2 * k by omega]
      exact sumTo_split (2 * k) (2 * k) S
    have hleft : sumTo (2 * k) S = S 0 + sumTo (2 * k - 1) (fun r => S (1 + r)) := by
      conv => lhs; rw [show 2 * k = 1 + (2 * k - 1) by omega]
      rw [sumTo_split 1 (2 * k - 1) S]
      simp only [sumTo_succ, sumTo_zero]; grind
    have hright : sumTo (2 * k) (fun r => S (2 * k + r)) =
        S (2 * k) + sumTo (2 * k - 1) (fun r => S (2 * k + 1 + r)) := by
      have hsp := sumTo_split 1 (2 * k - 1) (fun r => S (2 * k + r))
      rw [show 1 + (2 * k - 1) = 2 * k by omega] at hsp
      rw [hsp]
      simp only [sumTo_succ, sumTo_zero]
      have hc : sumTo (2 * k - 1) (fun i => S (2 * k + (1 + i))) =
          sumTo (2 * k - 1) (fun i => S (2 * k + 1 + i)) :=
        sumTo_congr (fun i _ => by congr 1; omega)
      rw [hc]; grind
    have hmirror : sumTo (2 * k - 1) (fun r => S (2 * k + 1 + r)) =
        sumTo (2 * k - 1) (fun r => S (r + 1)) := by
      rw [← sumTo_rev (2 * k - 1) (fun r => S (r + 1))]
      apply sumTo_congr
      intro r hr
      have heq : 2 * k + 1 + r = n - ((2 * k - 1 - 1 - r) + 1) := by omega
      rw [heq]
      exact hS_symm ((2 * k - 1 - 1 - r) + 1) (by omega)
    have hleft' : sumTo (2 * k - 1) (fun r => S (1 + r)) = sumTo (2 * k - 1) (fun r => S (r + 1)) :=
      sumTo_congr (fun r _ => by rw [Nat.add_comm])
    rw [hsplit1, hleft, hright, h0, hS_2k, hmirror, hleft']
    grind
  have hunif : 4 * (sumTo (2 * k - 1) (fun r => S (r + 1)) + E2k) ≤ (4 * natA k) * (4 * natA k) * c := by
    have h := zhou_uniform hz
    rw [hdouble] at h
    have hn4 : (natA n : α) = 4 * natA k := by
      change natA (4 * k) = 4 * natA k
      rw [natA_mul, natA_four]
    rw [hn4] at h
    grind
  have htri_pair : ∀ j, j < k - 1 → S 1 ≤ S (2 * j + 2) + S (2 * j + 3) := by
    intro j hj
    simp only [S]
    have hpt : ∀ i, i < n →
        d i ((i + 1) % n) ≤ d i ((i + (2 * j + 3)) % n) + d ((i + 1) % n) (((i + 1) % n + (2 * j + 2)) % n) := by
      intro i hi
      let w := (i + (2 * j + 3)) % n
      have hw : w < n := Nat.mod_lt _ hn
      have hi1 : (i + 1) % n < n := Nat.mod_lt _ hn
      have htri := hd.tri i w ((i + 1) % n) hi hw hi1
      have hmod : ((i + 1) % n + (2 * j + 2)) % n = w := by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]; congr 1; omega
      rw [hmod, hd.symm ((i + 1) % n) w hi1 hw]
      exact htri
    have hsum := sumTo_le_sumTo hpt
    rw [sumTo_add] at hsum
    have hshift : sumTo n (fun i => d ((i + 1) % n) (((i + 1) % n + (2 * j + 2)) % n)) =
        sumTo n (fun i => d i ((i + (2 * j + 2)) % n)) :=
      sumTo_shift_id n 1 (fun i => d i ((i + (2 * j + 2)) % n)) hn
    rw [hshift] at hsum
    grind
  have htri_sum : natA (k - 1) * S 1 ≤ sumTo (2 * k - 2) (fun r => S (r + 2)) := by
    have h1 : sumTo (k - 1) (fun _ => S 1) ≤
        sumTo (k - 1) (fun j => S (2 * j + 2) + S (2 * j + 3)) :=
      sumTo_le_sumTo htri_pair
    rw [sumTo_const] at h1
    have hpair_eq : ∀ (m : Nat) (f : Nat → α),
        sumTo m (fun j => f (2 * j) + f (2 * j + 1)) = sumTo (2 * m) f := by
      intro m f
      induction m with
      | zero => rfl
      | succ m ih =>
        rw [sumTo_succ, ih, show 2 * (m + 1) = (2 * m + 1) + 1 by omega, sumTo_succ, sumTo_succ]
        grind
    have h2 := hpair_eq (k - 1) (fun r => S (r + 2))
    have h2' : sumTo (k - 1) (fun j => S (2 * j + 2) + S (2 * j + 3)) =
        sumTo (2 * (k - 1)) (fun r => S (r + 2)) := by
      rw [← h2]
    rw [h2', show 2 * (k - 1) = 2 * k - 2 by omega] at h1
    exact h1
  have hS_split : sumTo (2 * k - 1) (fun r => S (r + 1)) =
      S 1 + sumTo (2 * k - 2) (fun r => S (r + 2)) := by
    conv => lhs; rw [show 2 * k - 1 = 1 + (2 * k - 2) by omega]
    rw [sumTo_split 1 (2 * k - 2) (fun r => S (r + 1))]
    simp only [sumTo_succ, sumTo_zero]
    have hc : sumTo (2 * k - 2) (fun i => S (1 + i + 1)) =
        sumTo (2 * k - 2) (fun i => S (i + 2)) :=
      sumTo_congr (fun i _ => by congr 1; omega)
    rw [hc]; grind
  have hk_add : (natA (k - 1) : α) + 1 = natA k := by
    rw [← natA_one, ← natA_add, show (k - 1) + 1 = k by omega]
  have hmain1 : 4 * (natA k * S 1 + E2k) ≤ (4 * natA k) * (4 * natA k) * c := by
    rw [hS_split] at hunif
    have hstep : S 1 + natA (k - 1) * S 1 + E2k ≤ S 1 + sumTo (2 * k - 2) (fun r => S (r + 2)) + E2k := by
      have h1 := add_le_add_ring (Std.IsPreorder.le_refl (S 1)) htri_sum
      exact add_le_add_ring h1 (Std.IsPreorder.le_refl E2k)
    have hL : S 1 + natA (k - 1) * S 1 + E2k = natA k * S 1 + E2k := by grind
    rw [hL] at hstep
    have h4 := OrderedRing.mul_le_mul_of_nonneg_left hstep (by grind : (0 : α) ≤ 4)
    exact Std.IsPreorder.le_trans _ _ _ h4 hunif
  have hdiam : 4 * E2k ≤ 4 * (2 * natA k) * c := by
    have hpt : ∀ i, i < 2 * k → 4 * d i (i + 2 * k) ≤ 4 * c :=
      fun i hi => zhou_pair_hom hd hz (by omega) (by omega) (by omega)
    have hs := sumTo_le_sumTo hpt
    rw [sumTo_mul_left, sumTo_const, natA_mul, natA_two] at hs
    grind
  have h6k2 : (natA (6 * k - 2) : α) + 2 = 6 * natA k := by
    have h1 : (natA (6 * k - 2) : α) + natA 2 = natA (6 * k) := by
      rw [← natA_add, show (6 * k - 2) + 2 = 6 * k by omega]
    have h6 : (natA 6 : α) = 6 := by simp [natA]; grind
    rw [natA_two, natA_mul, h6] at h1
    exact h1
  have hcomb : (4 * natA k) * (S 1 + E2k) ≤ (4 * natA k) * (natA (6 * k - 2) * c) := by
    have hdiam_scaled : natA (k - 1) * (4 * E2k) ≤ natA (k - 1) * (4 * (2 * natA k) * c) :=
      OrderedRing.mul_le_mul_of_nonneg_left hdiam (natA_nonneg (k - 1))
    have hsum := add_le_add_ring hmain1 hdiam_scaled
    have hL : 4 * (natA k * S 1 + E2k) + natA (k - 1) * (4 * E2k) =
        (4 * natA k) * (S 1 + E2k) := by grind
    have hR : (4 * natA k) * (4 * natA k) * c + natA (k - 1) * (4 * (2 * natA k) * c) =
        (4 * natA k) * (natA (6 * k - 2) * c) := by grind
    rw [hL, hR] at hsum
    exact hsum
  have hpos : (0 : α) < 4 * natA k := by
    have hkpos : (0 : α) < natA k := natA_pos (by omega)
    grind
  exact le_of_mul_le_mul_pos_left hpos hcomb

end MobiusLadders

-- ============================================================================
-- INFINITE FAMILY 2: EVERY ODD PRISM Y_{2k+1} = C_{2k+1} □ K_2 (k ≥ 1)
-- ============================================================================

section OddPrisms

variable {α : Type} [Field α] [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [OrderedRing α]

/-- Total edge sum of the prism graph C_m □ K_2 on 2m vertices (top 0..m-1, bottom m..2m-1). -/
def prismEdgeSum (m : Nat) (d : Nat → Nat → α) : α :=
  sumTo m (fun i => d i ((i + 1) % m) + d (m + i) (m + (i + 1) % m)) +
    sumTo m (fun i => d i (m + i))

/--
**Theorem 2.2 (Infinite Family: Every Odd Prism Y_{2k+1} = C_{2k+1} □ K_2, k ≥ 1).**
For every `k ≥ 1` (`m = 2k + 1`) and every pseudometric `d` on `2m = 4k + 2` vertices
obeying Zhou's copositive mass bound `c`, the sum of distances over all `3m = 6k + 3`
edges of `C_{2k+1} □ K_2` is at most `(6k + 1) · c = (3m - 2) · c = MaxCut(Y_{2k+1}) · c`.
-/
theorem odd_prism_bound (k : Nat) (hk : 1 ≤ k) (d : Nat → Nat → α) (c : α)
    (hd : IsPseudometric (2 * (2 * k + 1)) d) (hz : ZhouBound (2 * (2 * k + 1)) d c) :
    prismEdgeSum (2 * k + 1) d ≤ natA (6 * k + 1) * c := by
  let m := 2 * k + 1
  have hm : 0 < m := by omega
  let A : Nat → α := fun r => sumTo m (fun i => d i ((i + r) % m) + d (m + i) (m + (i + r) % m))
  let B : Nat → α := fun r => sumTo m (fun i => d i (m + (i + r) % m) + d (m + i) ((i + r) % m))
  let R : α := sumTo m (fun i => d i (m + i))
  have hA_symm : ∀ r, r < m → A (m - r) = A r := by
    intro r hr
    simp only [A]
    rw [← sumTo_shift_id m r (fun i => d i ((i + (m - r)) % m) + d (m + i) (m + (i + (m - r)) % m)) hm]
    apply sumTo_congr
    intro i hi
    have h1 : (i + r) % m < m := Nat.mod_lt _ hm
    have h2 : (((i + r) % m) + (m - r)) % m = i := by
      have ha : ((i + r) % m + (m - r)) % m = (i + r + (m - r)) % m := by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      rw [ha, show i + r + (m - r) = i + m by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hi]
    rw [h2, hd.symm ((i + r) % m) i (by omega) (by omega),
        hd.symm (m + (i + r) % m) (m + i) (by omega) (by omega)]
  have hB_symm : ∀ r, r < m → B (m - r) = B r := by
    intro r hr
    simp only [B]
    rw [← sumTo_shift_id m r (fun i => d i (m + (i + (m - r)) % m) + d (m + i) ((i + (m - r)) % m)) hm]
    apply sumTo_congr
    intro i hi
    have h1 : (i + r) % m < m := Nat.mod_lt _ hm
    have h2 : (((i + r) % m) + (m - r)) % m = i := by
      have ha : ((i + r) % m + (m - r)) % m = (i + r + (m - r)) % m := by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      rw [ha, show i + r + (m - r) = i + m by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hi]
    rw [h2, hd.symm ((i + r) % m) (m + i) (by omega) (by omega),
        hd.symm (m + (i + r) % m) i (by omega) (by omega)]
    grind
  have hA0 : A 0 = 0 := by
    simp only [A]
    rw [sumTo_congr (g := fun _ => (0 : α)) (fun i hi => by
      rw [Nat.add_zero, Nat.mod_eq_of_lt hi, hd.self i (by omega), hd.self (m + i) (by omega)]; grind),
      sumTo_const]; grind
  have hB0 : B 0 = 2 * R := by
    simp only [B, R]
    rw [sumTo_congr (fun i hi => by
      rw [Nat.add_zero, Nat.mod_eq_of_lt hi, hd.symm (m + i) i (by omega) (by omega)])]
    rw [show sumTo m (fun i => d i (m + i) + d i (m + i)) = sumTo m (fun i => 2 * d i (m + i)) from
      sumTo_congr (fun i _ => by grind), sumTo_mul_left]
  have hdouble : sumTo (2 * m) (fun u => sumTo (2 * m) (fun v => d u v)) =
      2 * sumTo k (fun r => A (r + 1)) + 2 * R + 2 * sumTo k (fun r => B (r + 1)) := by
    rw [show 2 * m = m + m by omega]
    rw [sumTo_split m m (fun u => sumTo (m + m) (fun v => d u v))]
    have hsp_v1 : sumTo m (fun u => sumTo (m + m) (fun v => d u v)) =
        sumTo m (fun u => sumTo m (fun v => d u v) + sumTo m (fun v => d u (m + v))) :=
      sumTo_congr (fun u _ => sumTo_split m m (fun v => d u v))
    have hsp_v2 : sumTo m (fun u => sumTo (m + m) (fun v => d (m + u) v)) =
        sumTo m (fun u => sumTo m (fun v => d (m + u) v) + sumTo m (fun v => d (m + u) (m + v))) :=
      sumTo_congr (fun u _ => sumTo_split m m (fun v => d (m + u) v))
    rw [hsp_v1, hsp_v2, sumTo_add, sumTo_add]
    have hreidx_blk : ∀ (g : Nat → Nat → α),
        sumTo m (fun u => sumTo m (fun v => g u v)) =
          sumTo m (fun r => sumTo m (fun u => g u ((u + r) % m))) := by
      intro g
      have h1 : ∀ u, u < m → sumTo m (fun v => g u v) = sumTo m (fun r => g u ((u + r) % m)) := by
        intro u _
        rw [← sumTo_shift_id m u (fun j => g u j) hm]
        exact sumTo_congr (fun r _ => by rw [Nat.add_comm])
      rw [sumTo_congr h1, sumTo_swap]
    rw [hreidx_blk (fun u v => d u v), hreidx_blk (fun u v => d u (m + v)),
        hreidx_blk (fun u v => d (m + u) v), hreidx_blk (fun u v => d (m + u) (m + v))]
    have hsumA : sumTo m (fun r => sumTo m (fun u => d u ((u + r) % m))) +
        sumTo m (fun r => sumTo m (fun u => d (m + u) (m + (u + r) % m))) = sumTo m A := by
      rw [← sumTo_add]; exact sumTo_congr (fun r _ => (sumTo_add m _ _).symm)
    have hsumB : sumTo m (fun r => sumTo m (fun u => d u (m + (u + r) % m))) +
        sumTo m (fun r => sumTo m (fun u => d (m + u) ((u + r) % m))) = sumTo m B := by
      rw [← sumTo_add]; exact sumTo_congr (fun r _ => (sumTo_add m _ _).symm)
    have hregroup :
        sumTo m (fun r => sumTo m (fun u => d u ((u + r) % m))) +
          sumTo m (fun r => sumTo m (fun u => d u (m + (u + r) % m))) +
          (sumTo m (fun r => sumTo m (fun u => d (m + u) ((u + r) % m))) +
            sumTo m (fun r => sumTo m (fun u => d (m + u) (m + (u + r) % m)))) =
        sumTo m A + sumTo m B := by
      rw [← hsumA, ← hsumB]; grind
    rw [hregroup]
    have hfold : ∀ (F : Nat → α), (∀ r, r < m → F (m - r) = F r) →
        sumTo m F = F 0 + 2 * sumTo k (fun r => F (r + 1)) := by
      intro F hF
      have hsp1 : sumTo m F = F 0 + sumTo (2 * k) (fun r => F (1 + r)) := by
        conv => lhs; rw [show m = 1 + 2 * k by omega]
        rw [sumTo_split 1 (2 * k) F]
        simp only [sumTo_succ, sumTo_zero]; grind
      have hsp2 : sumTo (2 * k) (fun r => F (1 + r)) =
          sumTo k (fun r => F (1 + r)) + sumTo k (fun r => F (1 + (k + r))) := by
        conv => lhs; rw [show 2 * k = k + k by omega]
        exact sumTo_split k k (fun r => F (1 + r))
      have hm1 : sumTo k (fun r => F (1 + r)) = sumTo k (fun r => F (r + 1)) :=
        sumTo_congr (fun r _ => by rw [Nat.add_comm])
      have hm2 : sumTo k (fun r => F (1 + (k + r))) = sumTo k (fun r => F (r + 1)) := by
        rw [← sumTo_rev k (fun r => F (r + 1))]
        apply sumTo_congr
        intro r hr
        rw [show 1 + (k + r) = m - ((k - 1 - r) + 1) by omega]
        exact hF ((k - 1 - r) + 1) (by omega)
      rw [hsp1, hsp2, hm1, hm2]; grind
    rw [hfold A hA_symm, hfold B hB_symm, hA0, hB0]
    grind
  have hunif : 2 * sumTo k (fun r => A (r + 1)) + 2 * R + 2 * sumTo k (fun r => B (r + 1)) ≤
      2 * natA m * natA m * c := by
    have h := zhou_uniform hz
    rw [hdouble, natA_mul, natA_two] at h
    have h2 : 2 * (2 * sumTo k (fun r => A (r + 1)) + 2 * R + 2 * sumTo k (fun r => B (r + 1))) ≤
        2 * (2 * natA m * natA m * c) := by grind
    exact le_of_mul_le_mul_pos_left (by grind : (0 : α) < 2) h2
  have hA_adj : ∀ r, 1 ≤ r → r + 1 ≤ k + 1 → A 1 ≤ A r + A (r + 1) := by
    intro r hr1 hrk
    simp only [A]
    have hpt : ∀ i, i < m →
        d i ((i + 1) % m) + d (m + i) (m + (i + 1) % m) ≤
        (d i ((i + (r + 1)) % m) + d (m + i) (m + (i + (r + 1)) % m)) +
        (d ((i + 1) % m) (((i + 1) % m + r) % m) + d (m + (i + 1) % m) (m + ((i + 1) % m + r) % m)) := by
      intro i hi
      let w := (i + (r + 1)) % m
      have hw : w < m := Nat.mod_lt _ hm
      have hi1 : (i + 1) % m < m := Nat.mod_lt _ hm
      have hmod : ((i + 1) % m + r) % m = w := by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]; congr 1; omega
      have ht1 := hd.tri i w ((i + 1) % m) (by omega) (by omega) (by omega)
      have ht2 := hd.tri (m + i) (m + w) (m + (i + 1) % m) (by omega) (by omega) (by omega)
      rw [hmod, hd.symm ((i + 1) % m) w (by omega) (by omega),
          hd.symm (m + (i + 1) % m) (m + w) (by omega) (by omega)]
      grind
    have hsum := sumTo_le_sumTo hpt
    conv at hsum => rhs; rw [sumTo_add]
    have hshift : sumTo m (fun i => d ((i + 1) % m) (((i + 1) % m + r) % m) +
        d (m + (i + 1) % m) (m + ((i + 1) % m + r) % m)) =
        sumTo m (fun i => d i ((i + r) % m) + d (m + i) (m + (i + r) % m)) :=
      sumTo_shift_id m 1 (fun i => d i ((i + r) % m) + d (m + i) (m + (i + r) % m)) hm
    rw [hshift] at hsum
    grind
  have hA_last : A 1 ≤ 2 * A k := by
    have h1 := hA_adj k hk (Nat.le_refl _)
    have hsym : A (k + 1) = A k := by
      rw [show k + 1 = m - k by omega]
      exact hA_symm k (by omega)
    rw [hsym] at h1
    grind
  have hA_chain : natA (k - 1) * A 1 ≤ 2 * sumTo (k - 1) (fun r => A (r + 2)) :=
    pair_chain_bound (A 1) (k - 1) (fun r => A (r + 2))
      (fun j hj => hA_adj (j + 2) (by omega) (by omega))
      (fun hkp => by
        rw [show (k - 1 - 1) + 2 = k by omega]
        exact hA_last)
  have hB_adj : ∀ r, 1 ≤ r → r + 1 ≤ k + 1 → A 1 ≤ B r + B (r + 1) := by
    intro r hr1 hrk
    simp only [A, B]
    have hpt : ∀ i, i < m →
        d i ((i + 1) % m) + d (m + i) (m + (i + 1) % m) ≤
        (d i (m + (i + (r + 1)) % m) + d (m + i) ((i + (r + 1)) % m)) +
        (d ((i + 1) % m) (m + ((i + 1) % m + r) % m) + d (m + (i + 1) % m) (((i + 1) % m + r) % m)) := by
      intro i hi
      let w := (i + (r + 1)) % m
      have hw : w < m := Nat.mod_lt _ hm
      have hi1 : (i + 1) % m < m := Nat.mod_lt _ hm
      have hmod : ((i + 1) % m + r) % m = w := by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]; congr 1; omega
      have ht1 := hd.tri i (m + w) ((i + 1) % m) (by omega) (by omega) (by omega)
      have ht2 := hd.tri (m + i) w (m + (i + 1) % m) (by omega) (by omega) (by omega)
      rw [hmod, hd.symm ((i + 1) % m) (m + w) (by omega) (by omega),
          hd.symm (m + (i + 1) % m) w (by omega) (by omega)]
      grind
    have hsum := sumTo_le_sumTo hpt
    conv at hsum => rhs; rw [sumTo_add]
    have hshift : sumTo m (fun i => d ((i + 1) % m) (m + ((i + 1) % m + r) % m) +
        d (m + (i + 1) % m) (((i + 1) % m + r) % m)) =
        sumTo m (fun i => d i (m + (i + r) % m) + d (m + i) ((i + r) % m)) :=
      sumTo_shift_id m 1 (fun i => d i (m + (i + r) % m) + d (m + i) ((i + r) % m)) hm
    rw [hshift] at hsum
    grind
  have hB_last : A 1 ≤ 2 * B k := by
    have h1 := hB_adj k hk (Nat.le_refl _)
    have hsym : B (k + 1) = B k := by
      rw [show k + 1 = m - k by omega]
      exact hB_symm k (by omega)
    rw [hsym] at h1
    grind
  have hB_chain : natA k * A 1 ≤ 2 * sumTo k (fun r => B (r + 1)) :=
    pair_chain_bound (A 1) k (fun r => B (r + 1))
      (fun j hj => hB_adj (j + 1) (by omega) (by omega))
      (fun _ => by
        rw [show (k - 1) + 1 = k by omega]
        exact hB_last)
  have hA_split : sumTo k (fun r => A (r + 1)) =
      A 1 + sumTo (k - 1) (fun r => A (r + 2)) := by
    conv => lhs; rw [show k = 1 + (k - 1) by omega]
    rw [sumTo_split 1 (k - 1) (fun r => A (r + 1))]
    simp only [sumTo_succ, sumTo_zero]
    have hc : sumTo (k - 1) (fun i => A (1 + i + 1)) = sumTo (k - 1) (fun i => A (i + 2)) :=
      sumTo_congr (fun i _ => by congr 1; omega)
    rw [hc]; grind
  have hk_add : (natA (k - 1) : α) + 1 = natA k := by
    rw [← natA_one, ← natA_add, show (k - 1) + 1 = k by omega]
  have hm_cast : (natA m : α) = 2 * natA k + 1 := by
    change natA (2 * k + 1) = 2 * natA k + 1
    rw [natA_add, natA_mul, natA_two, natA_one]
  have hmain1 : natA m * A 1 + 2 * R ≤ 2 * natA m * natA m * c := by
    rw [hA_split] at hunif
    have hstep1 : 2 * A 1 + natA (k - 1) * A 1 + 2 * R + natA k * A 1 ≤
        2 * (A 1 + sumTo (k - 1) (fun r => A (r + 2))) + 2 * R + 2 * sumTo k (fun r => B (r + 1)) := by
      have h1 : 2 * A 1 + natA (k - 1) * A 1 ≤ 2 * A 1 + 2 * sumTo (k - 1) (fun r => A (r + 2)) := by grind
      have h2 : 2 * (A 1 + sumTo (k - 1) (fun r => A (r + 2))) = 2 * A 1 + 2 * sumTo (k - 1) (fun r => A (r + 2)) := by grind
      rw [h2]; grind
    have hL : 2 * A 1 + natA (k - 1) * A 1 + 2 * R + natA k * A 1 = natA m * A 1 + 2 * R := by grind
    rw [hL] at hstep1
    exact Std.IsPreorder.le_trans _ _ _ hstep1 hunif
  have hrung : R ≤ natA m * c := by
    have hpt : ∀ i, i < m → 4 * d i (m + i) ≤ 4 * c :=
      fun i hi => zhou_pair_hom hd hz (by omega) (by omega) (by omega)
    have hs := sumTo_le_sumTo hpt
    rw [sumTo_mul_left, sumTo_const] at hs
    have h4 : 4 * R ≤ 4 * (natA m * c) := by grind
    exact le_of_mul_le_mul_pos_left (by grind : (0 : α) < 4) h4
  have hm2_cast : (natA (m - 2) : α) + 2 = natA m := by
    rw [← natA_two, ← natA_add, show (m - 2) + 2 = m by omega]
  have h6k1_cast : (natA (6 * k + 1) : α) + 2 = 3 * natA m := by
    have h1 : (natA (6 * k + 1) : α) + natA 2 = natA (3 * m) := by
      rw [← natA_add, show (6 * k + 1) + 2 = 3 * m by omega]
    have h3 : (natA 3 : α) = 3 := by simp [natA]; grind
    rw [natA_two, natA_mul, h3] at h1
    exact h1
  have hcomb : natA m * (A 1 + R) ≤ natA m * (natA (6 * k + 1) * c) := by
    have hr_scaled := OrderedRing.mul_le_mul_of_nonneg_left hrung (natA_nonneg (m - 2))
    have hsum := add_le_add_ring hmain1 hr_scaled
    have hL : (natA m * A 1 + 2 * R) + natA (m - 2) * R = natA m * (A 1 + R) := by grind
    have hR : 2 * natA m * natA m * c + natA (m - 2) * (natA m * c) =
        natA m * (natA (6 * k + 1) * c) := by grind
    rw [hL, hR] at hsum
    exact hsum
  exact le_of_mul_le_mul_pos_left (natA_pos hm) hcomb

end OddPrisms

-- ============================================================================
-- BENCHMARK NON-BIPARTITE GRAPHS: MOSER SPINDLE, C_9(1,2), C_8(1,2)
-- ============================================================================

section BenchmarkGraphs

variable {α : Type} [Field α] [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [OrderedRing α]

/-- **Theorem 2.3 (Moser Spindle: 7 vertices, 11 edges, MaxCut = 8).** -/
theorem moser_spindle_bound (d : Nat → Nat → α) (c : α)
    (hd : IsPseudometric 7 d) (hz : ZhouBound 7 d c) :
    d 0 1 + d 0 2 + d 1 2 + d 1 3 + d 2 3 +
      d 0 4 + d 0 5 + d 4 5 + d 4 6 + d 5 6 + d 3 6 ≤ 8 * c := by
  have hL := hz (fun i => if i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 then 1 else 0) (by intro i _; grind)
  have hR := hz (fun i => if i = 0 ∨ i = 4 ∨ i = 5 ∨ i = 6 then 1 else 0) (by intro i _; grind)
  simp only [sumTo_succ, sumTo_zero] at hL hR
  have s := hd.symm
  have z := hd.self
  have htri := hd.tri 3 0 6 (by omega) (by omega) (by omega)
  grind

/-- **Theorem 2.4 (Circulant C_9(1,2): 9 vertices, 18 edges, MaxCut = 12, Exact Rank = 27/2).** -/
theorem circulant_c9_12_bound (d : Nat → Nat → α) (c : α)
    (hd : IsPseudometric 9 d) (hz : ZhouBound 9 d c) :
    2 * (sumTo 9 (fun i => d i ((i + 1) % 9)) + sumTo 9 (fun i => d i ((i + 2) % 9))) ≤ 27 * c := by
  have hu := hz (fun _ => 1) (by intro i _; grind)
  simp only [sumTo_succ, sumTo_zero] at hu ⊢
  have s := hd.symm
  have z := hd.self
  have t := hd.tri
  have a0 := t 0 4 1 (by omega) (by omega) (by omega)
  have a1 := t 1 5 2 (by omega) (by omega) (by omega)
  have a2 := t 2 6 3 (by omega) (by omega) (by omega)
  have a3 := t 3 7 4 (by omega) (by omega) (by omega)
  have a4 := t 4 8 5 (by omega) (by omega) (by omega)
  have a5 := t 5 0 6 (by omega) (by omega) (by omega)
  have a6 := t 6 1 7 (by omega) (by omega) (by omega)
  have a7 := t 7 2 8 (by omega) (by omega) (by omega)
  have a8 := t 8 3 0 (by omega) (by omega) (by omega)
  have b0 := t 0 5 2 (by omega) (by omega) (by omega)
  have b1 := t 1 6 3 (by omega) (by omega) (by omega)
  have b2 := t 2 7 4 (by omega) (by omega) (by omega)
  have b3 := t 3 8 5 (by omega) (by omega) (by omega)
  have b4 := t 4 0 6 (by omega) (by omega) (by omega)
  have b5 := t 5 1 7 (by omega) (by omega) (by omega)
  have b6 := t 6 2 8 (by omega) (by omega) (by omega)
  have b7 := t 7 3 0 (by omega) (by omega) (by omega)
  have b8 := t 8 4 1 (by omega) (by omega) (by omega)
  grind

/-- **Theorem 2.5 (Circulant C_8(1,2): 8 vertices, 16 edges, MaxCut = 12).** -/
theorem circulant_c8_12_bound (d : Nat → Nat → α) (c : α)
    (hd : IsPseudometric 8 d) (hz : ZhouBound 8 d c) :
    sumTo 8 (fun i => d i ((i + 1) % 8)) + sumTo 8 (fun i => d i ((i + 2) % 8)) ≤ 12 * c := by
  have hu := hz (fun _ => 1) (by intro i _; grind)
  -- Step-2 pair Zhou bounds: d(i, (i+2)%8) ≤ c
  have p0 := zhou_pair_hom hd hz (u := 0) (v := 2) (by omega) (by omega) (by omega)
  have p1 := zhou_pair_hom hd hz (u := 1) (v := 3) (by omega) (by omega) (by omega)
  have p2 := zhou_pair_hom hd hz (u := 2) (v := 4) (by omega) (by omega) (by omega)
  have p3 := zhou_pair_hom hd hz (u := 3) (v := 5) (by omega) (by omega) (by omega)
  have p4 := zhou_pair_hom hd hz (u := 4) (v := 6) (by omega) (by omega) (by omega)
  have p5 := zhou_pair_hom hd hz (u := 5) (v := 7) (by omega) (by omega) (by omega)
  have p6 := zhou_pair_hom hd hz (u := 6) (v := 0) (by omega) (by omega) (by omega)
  have p7 := zhou_pair_hom hd hz (u := 7) (v := 1) (by omega) (by omega) (by omega)
  simp only [sumTo_succ, sumTo_zero] at hu ⊢
  have s := hd.symm
  have z := hd.self
  have t := hd.tri
  have a0 := t 0 4 1 (by omega) (by omega) (by omega)
  have a1 := t 1 5 2 (by omega) (by omega) (by omega)
  have a2 := t 2 6 3 (by omega) (by omega) (by omega)
  have a3 := t 3 7 4 (by omega) (by omega) (by omega)
  have a4 := t 4 0 5 (by omega) (by omega) (by omega)
  have a5 := t 5 1 6 (by omega) (by omega) (by omega)
  have a6 := t 6 2 7 (by omega) (by omega) (by omega)
  have a7 := t 7 3 0 (by omega) (by omega) (by omega)
  have b0 := t 0 5 2 (by omega) (by omega) (by omega)
  have b1 := t 1 6 3 (by omega) (by omega) (by omega)
  have b2 := t 2 7 4 (by omega) (by omega) (by omega)
  have b3 := t 3 0 5 (by omega) (by omega) (by omega)
  have b4 := t 4 1 6 (by omega) (by omega) (by omega)
  have b5 := t 5 2 7 (by omega) (by omega) (by omega)
  have b6 := t 6 3 0 (by omega) (by omega) (by omega)
  have b7 := t 7 4 1 (by omega) (by omega) (by omega)
  grind

end BenchmarkGraphs

-- ============================================================================
-- INFINITE FAMILY 3: BRIDGE-GLUED K_{2k}^- SPINDLES (k ≥ 2, generalizing Moser)
-- ============================================================================

section BridgeSpindles

variable {α : Type} [Field α] [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [OrderedRing α]

/--
Vertices of the `k`-spindle (`n = 4k - 1`, `k ≥ 2`):
  - Shared apex: `0`
  - Left clique `K_{2k}` minus edge `(0, 2k - 1)`: vertices `{0, 1, …, 2k - 1}`
  - Right clique `K_{2k}` minus edge `(0, 4k - 2)`: vertices `{0, 2k, …, 4k - 2}`
  - Bridge edge: `(2k - 1, 4k - 2)`
Total edges: `4k^2 - 2k - 1`, MaxCut: `2k^2`. For `k = 2`, this is the Moser spindle.
-/
def spindleDoubleEdgeSum (k : Nat) (d : Nat → Nat → α) : α :=
  -- 2 * (all edges in Left clique minus (0, 2k - 1))
  (sumTo (2 * k) (fun u => sumTo (2 * k) (fun v => d u v)) - 2 * d 0 (2 * k - 1)) +
  -- 2 * (all edges in Right clique minus (0, 4k - 2))
  (sumTo (2 * k) (fun u => sumTo (2 * k) (fun v =>
      d (if u = 0 then 0 else 2 * k - 1 + u) (if v = 0 then 0 else 2 * k - 1 + v))) -
    2 * d 0 (4 * k - 2)) +
  -- 2 * bridge edge (2k - 1, 4k - 2)
  2 * d (2 * k - 1) (4 * k - 2)

/-- Helper: restrict a Zhou bound on `n` vertices to any subset via indicator vector `a`. -/
theorem zhou_indicator_left (k : Nat) (hk : 2 ≤ k) (d : Nat → Nat → α) (c : α)
    (hz : ZhouBound (4 * k - 1) d c) :
    2 * sumTo (2 * k) (fun u => sumTo (2 * k) (fun v => d u v)) ≤
      natA (2 * k) * natA (2 * k) * c := by
  let n := 4 * k - 1
  let a : Nat → α := fun i => if i < 2 * k then 1 else 0
  have ha : ∀ i, i < n → 0 ≤ a i := fun i _ => by simp only [a]; split <;> grind
  have h := hz a ha
  have hsum_a : sumTo n a = natA (2 * k) := by
    have hsp := sumTo_split (2 * k) (2 * k - 1) a
    rw [show 2 * k + (2 * k - 1) = n by omega] at hsp
    rw [hsp]
    have h1 : sumTo (2 * k) a = natA (2 * k) := by
      rw [sumTo_congr (g := fun _ => (1 : α)) (fun i hi => by simp [a, hi]), sumTo_const]; grind
    have h2 : sumTo (2 * k - 1) (fun i => a (2 * k + i)) = 0 := by
      rw [sumTo_congr (g := fun _ => (0 : α)) (fun i _ => by
        have : ¬ (2 * k + i < 2 * k) := by omega
        simp [a, this]), sumTo_const]; grind
    rw [h1, h2]; grind
  have hinner : ∀ u, u < 2 * k →
      sumTo n (fun v => a u * a v * d u v) = sumTo (2 * k) (fun v => d u v) := by
    intro u hu
    have hsp := sumTo_split (2 * k) (2 * k - 1) (fun v => a u * a v * d u v)
    rw [show 2 * k + (2 * k - 1) = n by omega] at hsp
    rw [hsp]
    have h1 : sumTo (2 * k) (fun v => a u * a v * d u v) = sumTo (2 * k) (fun v => d u v) :=
      sumTo_congr (fun v hv => by simp [a, hu, hv]; grind)
    have h2 : sumTo (2 * k - 1) (fun i => a u * a (2 * k + i) * d u (2 * k + i)) = 0 := by
      rw [sumTo_congr (g := fun _ => (0 : α)) (fun i _ => by
        have : ¬ (2 * k + i < 2 * k) := by omega
        simp [a, this]; grind), sumTo_const]; grind
    rw [h1, h2]; grind
  have hdouble : sumTo n (fun u => sumTo n (fun v => a u * a v * d u v)) =
      sumTo (2 * k) (fun u => sumTo (2 * k) (fun v => d u v)) := by
    have hsp := sumTo_split (2 * k) (2 * k - 1) (fun u => sumTo n (fun v => a u * a v * d u v))
    rw [show 2 * k + (2 * k - 1) = n by omega] at hsp
    rw [hsp]
    have h1 : sumTo (2 * k) (fun u => sumTo n (fun v => a u * a v * d u v)) =
        sumTo (2 * k) (fun u => sumTo (2 * k) (fun v => d u v)) :=
      sumTo_congr hinner
    have h2 : sumTo (2 * k - 1) (fun i => sumTo n (fun v => a (2 * k + i) * a v * d (2 * k + i) v)) = 0 := by
      rw [sumTo_congr (g := fun _ => (0 : α)) (fun i _ => by
        have hnot : ¬ (2 * k + i < 2 * k) := by omega
        rw [sumTo_congr (g := fun _ => (0 : α)) (fun v _ => by simp [a, hnot]; grind), sumTo_const]; grind),
        sumTo_const]; grind
    rw [h1, h2]; grind
  rw [hsum_a, hdouble] at h
  exact h

theorem zhou_indicator_right (k : Nat) (hk : 2 ≤ k) (d : Nat → Nat → α) (c : α)
    (hz : ZhouBound (4 * k - 1) d c) :
    2 * sumTo (2 * k) (fun u => sumTo (2 * k) (fun v =>
        d (if u = 0 then 0 else 2 * k - 1 + u) (if v = 0 then 0 else 2 * k - 1 + v))) ≤
      natA (2 * k) * natA (2 * k) * c := by
  let n := 4 * k - 1
  let a : Nat → α := fun i => if i = 0 ∨ 2 * k ≤ i then 1 else 0
  have ha : ∀ i, i < n → 0 ≤ a i := fun i _ => by simp only [a]; split <;> grind
  have h := hz a ha
  -- Helper: sumTo n (fun i => a i * f i) = f 0 + sumTo (2k - 1) (fun j => f (2k + j))
  have hpick : ∀ (f : Nat → α),
      sumTo n (fun i => a i * f i) =
        sumTo (2 * k) (fun u => f (if u = 0 then 0 else 2 * k - 1 + u)) := by
    intro f
    have hsp1 := sumTo_split 1 (4 * k - 2) (fun i => a i * f i)
    rw [show 1 + (4 * k - 2) = n by omega] at hsp1
    rw [hsp1]
    have h0 : sumTo 1 (fun i => a i * f i) = f 0 := by
      simp only [sumTo_succ, sumTo_zero, a]; grind
    have hsp2 := sumTo_split (2 * k - 1) (2 * k - 1) (fun i => a (1 + i) * f (1 + i))
    rw [show (2 * k - 1) + (2 * k - 1) = 4 * k - 2 by omega] at hsp2
    rw [h0, hsp2]
    have hmid : sumTo (2 * k - 1) (fun i => a (1 + i) * f (1 + i)) = 0 := by
      rw [sumTo_congr (g := fun _ => (0 : α)) (fun i hi => by
        have hnot : ¬ (1 + i = 0 ∨ 2 * k ≤ 1 + i) := by omega
        simp [a, hnot]; grind), sumTo_const]; grind
    have htail : sumTo (2 * k - 1) (fun i => a (1 + ((2 * k - 1) + i)) * f (1 + ((2 * k - 1) + i))) =
        sumTo (2 * k - 1) (fun i => f (2 * k + i)) :=
      sumTo_congr (fun i _ => by
        have hge : 1 + (2 * k - 1 + i) = 2 * k + i := by omega
        rw [hge]
        have hy : 2 * k + i = 0 ∨ 2 * k ≤ 2 * k + i := Or.inr (by omega)
        simp [a, hy]; grind)
    rw [hmid, htail]
    have hrhs := sumTo_split 1 (2 * k - 1) (fun u => f (if u = 0 then 0 else 2 * k - 1 + u))
    rw [show 1 + (2 * k - 1) = 2 * k by omega] at hrhs
    rw [hrhs]
    have hr0 : sumTo 1 (fun u => f (if u = 0 then 0 else 2 * k - 1 + u)) = f 0 := by
      simp only [sumTo_succ, sumTo_zero]; grind
    have hrt : sumTo (2 * k - 1) (fun i => f (if 1 + i = 0 then 0 else 2 * k - 1 + (1 + i))) =
        sumTo (2 * k - 1) (fun i => f (2 * k + i)) :=
      sumTo_congr (fun i _ => by
        have hne : 1 + i ≠ 0 := by omega
        have heq : 2 * k - 1 + (1 + i) = 2 * k + i := by omega
        simp [hne, heq])
    rw [hr0, hrt]; grind
  have hsum_a : sumTo n a = natA (2 * k) := by
    have h1 := hpick (fun _ => (1 : α))
    have hl : sumTo n a = sumTo n (fun i => a i * 1) := sumTo_congr (fun i _ => by grind)
    rw [hl, h1, sumTo_const]; grind
  have hdouble : sumTo n (fun u => sumTo n (fun v => a u * a v * d u v)) =
      sumTo (2 * k) (fun u => sumTo (2 * k) (fun v =>
        d (if u = 0 then 0 else 2 * k - 1 + u) (if v = 0 then 0 else 2 * k - 1 + v))) := by
    have h1 : sumTo n (fun u => sumTo n (fun v => a u * a v * d u v)) =
        sumTo n (fun u => a u * sumTo n (fun v => a v * d u v)) :=
      sumTo_congr (fun u _ => by
        rw [← sumTo_mul_left]
        exact sumTo_congr (fun v _ => by grind))
    rw [h1, hpick (fun u => sumTo n (fun v => a v * d u v))]
    exact sumTo_congr (fun u _ => hpick (fun v => d (if u = 0 then 0 else 2 * k - 1 + u) v))
  rw [hsum_a, hdouble] at h
  exact h

/--
**Theorem 2.6 (Infinite Family 3: Bridge-Glued K_{2k}^- Spindles, ∀ k ≥ 2).**
For every `k ≥ 2` and every pseudometric `d` on `4k - 1` vertices obeying Zhou's
bound `c`, the sum of distances over all `4k^2 - 2k - 1` edges of the `k`-spindle
is at most `2 k^2 · c = MaxCut(Spindle_k) · c` (doubled form: `≤ 4 k^2 · c`).
Specializes to the Moser spindle at `k = 2` (`8 · c`).
-/
theorem bridge_spindle_bound (k : Nat) (hk : 2 ≤ k) (d : Nat → Nat → α) (c : α)
    (hd : IsPseudometric (4 * k - 1) d) (hz : ZhouBound (4 * k - 1) d c) :
    spindleDoubleEdgeSum k d ≤ 2 * natA (2 * k * k) * c := by
  have hL := zhou_indicator_left k hk d c hz
  have hR := zhou_indicator_right k hk d c hz
  have htri := hd.tri (2 * k - 1) 0 (4 * k - 2) (by omega) (by omega) (by omega)
  have hsym := hd.symm (2 * k - 1) 0 (by omega) (by omega)
  rw [hsym] at htri
  have hsum := add_le_add_ring hL hR
  have h2tri : 4 * d (2 * k - 1) (4 * k - 2) ≤ 4 * (d 0 (2 * k - 1) + d 0 (4 * k - 2)) :=
    OrderedRing.mul_le_mul_of_nonneg_left htri (by grind : (0 : α) ≤ 4)
  have htot := add_le_add_ring hsum h2tri
  -- 2 * spindleDoubleEdgeSum k d ≤ 2 * (natA (2k))^2 * c = 2 * (2 * natA (2*k*k) * c)
  have h2k_sq : (natA (2 * k) : α) * natA (2 * k) = 2 * natA (2 * k * k) := by
    have h1 : (2 * k) * (2 * k) = 2 * (2 * k * k) := by grind
    rw [← natA_mul, h1, natA_mul, natA_two]
  have hgoal2 : 2 * spindleDoubleEdgeSum k d ≤ 2 * (2 * natA (2 * k * k) * c) := by
    simp only [spindleDoubleEdgeSum]
    have htot' : 2 * sumTo (2 * k) (fun u => sumTo (2 * k) (fun v => d u v)) +
        2 * sumTo (2 * k) (fun u => sumTo (2 * k) (fun v =>
          d (if u = 0 then 0 else 2 * k - 1 + u) (if v = 0 then 0 else 2 * k - 1 + v))) +
        4 * d (2 * k - 1) (4 * k - 2) ≤
        2 * (2 * natA (2 * k * k) * c) + 4 * (d 0 (2 * k - 1) + d 0 (4 * k - 2)) := by
      rw [h2k_sq] at htot
      grind
    grind
  exact le_of_mul_le_mul_pos_left (by grind : (0 : α) < 2) hgoal2

end BridgeSpindles

-- Axiom audit checks (verified during `lake build`):
#print axioms mobius_ladder_bound
#print axioms odd_prism_bound
#print axioms moser_spindle_bound
#print axioms circulant_c9_12_bound
#print axioms circulant_c8_12_bound
#print axioms bridge_spindle_bound

end MathFrontier.InfiniteGraphTensors
