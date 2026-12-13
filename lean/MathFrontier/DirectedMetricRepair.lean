/-
  MathFrontier.DirectedMetricRepair
  ==================================
  Unconditional, zero-dependency Lean 4.35.0 formalization of:
    1. Exact Softmax-to-Directed-Metric Repair Minimax Duality (epsilon_*):
       - Soundness (`repair_lower_bound`): sharp `k * ε` lower bound for every walk.
       - Constructive Achievability (`repair_achievable`): Bellman-Ford shortest-path
         closure + pigeonhole cycle deletion + Johnson potentials construct a nonnegative
         directed pseudometric attaining row oscillation `≤ ε`.
    2. Exact-1-Form Randers Gauge Zero-Circulation Obstruction (`randers_cycle_circulation_zero`).
    3. Sharp Product-Formula Two-Error Rigidity Threshold (`two_error_rigidity_zero` & `two_error_rigidity_sharp`).

  Verification standard: zero `sorry`, zero `native_decide`, standard Lean axioms only.
-/

namespace MathFrontier.DirectedMetricRepair

/-- A linearly ordered abelian group (instantiated by Int, Rat, Real, etc.). -/
class LinOrdAddGroup (α : Type u) extends Add α, Zero α, Neg α, Sub α, LE α, LT α where
  add_assoc : ∀ a b c : α, (a + b) + c = a + (b + c)
  zero_add : ∀ a : α, 0 + a = a
  add_zero : ∀ a : α, a + 0 = a
  add_comm : ∀ a b : α, a + b = b + a
  neg_add_cancel : ∀ a : α, -a + a = 0
  sub_eq_add_neg : ∀ a b : α, a - b = a + (-b)
  le_refl : ∀ a : α, a ≤ a
  le_trans : ∀ {a b c : α}, a ≤ b → b ≤ c → a ≤ c
  le_antisymm : ∀ {a b : α}, a ≤ b → b ≤ a → a = b
  le_total : ∀ a b : α, a ≤ b ∨ b ≤ a
  add_le_add_left : ∀ {a b : α}, a ≤ b → ∀ c : α, c + a ≤ c + b

instance : LinOrdAddGroup Int where
  add_assoc := Int.add_assoc
  zero_add := Int.zero_add
  add_zero := Int.add_zero
  add_comm := Int.add_comm
  neg_add_cancel := Int.add_left_neg
  sub_eq_add_neg := fun _ _ => Int.sub_eq_add_neg
  le_refl := Int.le_refl
  le_trans := Int.le_trans
  le_antisymm := Int.le_antisymm
  le_total := Int.le_total
  add_le_add_left := fun h c => Int.add_le_add_left h c

instance {α : Type u} [LinOrdAddGroup α] : Std.Associative (α := α) (· + ·) where
  assoc := LinOrdAddGroup.add_assoc

instance {α : Type u} [LinOrdAddGroup α] : Std.Commutative (α := α) (· + ·) where
  comm := LinOrdAddGroup.add_comm

section GroupLemmas

variable {α : Type u} [LinOrdAddGroup α]
open LinOrdAddGroup

theorem add_neg_cancel (a : α) : a + (-a) = 0 := by
  rw [add_comm, neg_add_cancel]

theorem sub_self_eq_zero (a : α) : a - a = 0 := by
  rw [sub_eq_add_neg, add_neg_cancel]

theorem neg_neg_eq (a : α) : -(-a) = a := by
  have h : -a + a = 0 := neg_add_cancel a
  have h2 : -(-a) + (-a + a) = -(-a) + 0 := congrArg (-(-a) + ·) h
  rw [← add_assoc, neg_add_cancel, zero_add, add_zero] at h2
  exact h2.symm

theorem neg_add (a b : α) : -(a + b) = (-a) + (-b) := by
  have h0 : (a + b) + ((-a) + (-b)) = 0 := by
    have hre : (a + b) + ((-a) + (-b)) = (a + (-a)) + (b + (-b)) := by ac_rfl
    rw [hre, add_neg_cancel, add_neg_cancel, add_zero]
  have h1 := congrArg (-(a + b) + ·) h0
  rw [← add_assoc, neg_add_cancel, zero_add, add_zero] at h1
  exact h1.symm

theorem add_le_add_right {a b : α} (h : a ≤ b) (c : α) : a + c ≤ b + c := by
  rw [add_comm a c, add_comm b c]
  exact add_le_add_left h c

theorem add_le_add {a b c d : α} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d :=
  le_trans (add_le_add_right h1 c) (add_le_add_left h2 b)

theorem sub_le_sub_right {a b : α} (h : a ≤ b) (c : α) : a - c ≤ b - c := by
  rw [sub_eq_add_neg, sub_eq_add_neg]
  exact add_le_add_right h (-c)

theorem sub_nonneg_of_le {a b : α} (h : a ≤ b) : (0 : α) ≤ b - a := by
  have h1 := sub_le_sub_right h a
  rw [sub_self_eq_zero] at h1
  exact h1

theorem le_add_of_sub_le {a b c : α} (h : a - b ≤ c) : a ≤ c + b := by
  have h1 := add_le_add_right h b
  rw [sub_eq_add_neg, add_assoc, neg_add_cancel, add_zero] at h1
  exact h1

theorem sub_le_of_le_add {a b c : α} (h : a ≤ c + b) : a - b ≤ c := by
  have h1 := add_le_add_right h (-b)
  rw [add_assoc, add_neg_cancel, add_zero, ← sub_eq_add_neg] at h1
  exact h1

theorem sub_add_sub_cancel (a b c : α) : (a - b) + (b - c) = a - c := by
  rw [sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg]
  rw [add_assoc, ← add_assoc (-b) b (-c), neg_add_cancel, zero_add]

theorem neg_sub (a b : α) : -(a - b) = b - a := by
  have h : (a - b) + (b - a) = 0 := by rw [sub_add_sub_cancel, sub_self_eq_zero]
  have h2 : -(a - b) + ((a - b) + (b - a)) = -(a - b) + 0 := congrArg (-(a - b) + ·) h
  rw [← add_assoc, neg_add_cancel, zero_add, add_zero] at h2
  exact h2.symm

theorem neg_le_neg {a b : α} (h : a ≤ b) : -b ≤ -a := by
  have h1 := add_le_add_left h (-b)
  rw [neg_add_cancel] at h1
  have h2 := add_le_add_right h1 (-a)
  rw [zero_add, add_assoc, add_neg_cancel, add_zero] at h2
  exact h2

theorem sub_le_sub {a b c d : α} (h1 : a ≤ b) (h2 : d ≤ c) : a - c ≤ b - d := by
  rw [sub_eq_add_neg, sub_eq_add_neg]
  exact add_le_add h1 (neg_le_neg h2)

/-- Natural-number scalar multiplication in an abelian group. -/
def nsmul : Nat → α → α
  | 0, _ => 0
  | k + 1, x => nsmul k x + x

theorem nsmul_succ (k : Nat) (x : α) : nsmul (k + 1) x = nsmul k x + x := rfl

/-- Order-minimum helper over a linearly ordered type. -/
noncomputable def minOrd (a b : α) : α :=
  @ite α (a ≤ b) (Classical.propDecidable _) a b

theorem minOrd_le_left (a b : α) : minOrd a b ≤ a := by
  unfold minOrd
  by_cases h : a ≤ b
  · simp [h, le_refl]
  · simp [h]
    rcases le_total a b with hab | hba
    · exact False.elim (h hab)
    · exact hba

theorem minOrd_le_right (a b : α) : minOrd a b ≤ b := by
  unfold minOrd
  by_cases h : a ≤ b
  · simp [h]
  · simp [h, le_refl]

theorem minOrd_eq_or (a b : α) : minOrd a b = a ∨ minOrd a b = b := by
  unfold minOrd
  by_cases h : a ≤ b
  · left; simp [h]
  · right; simp [h]

/-- Minimum of a function f : Fin (m + 1) → α. -/
noncomputable def finMin : ∀ {m : Nat}, (Fin (m + 1) → α) → α
  | 0, f => f ⟨0, Nat.zero_lt_succ 0⟩
  | m + 1, f => minOrd (finMin (fun i : Fin (m + 1) => f i.castSucc)) (f (Fin.last (m + 1)))

theorem finMin_le : ∀ {m : Nat} (f : Fin (m + 1) → α) (i : Fin (m + 1)), finMin f ≤ f i
  | 0, f, ⟨0, _⟩ => le_refl _
  | m + 1, f, i => by
    unfold finMin
    by_cases h : i.val < m + 1
    · have hi : i = (⟨i.val, h⟩ : Fin (m + 1)).castSucc := by apply Fin.ext; rfl
      rw [hi]
      exact le_trans (minOrd_le_left _ _) (finMin_le (fun j : Fin (m + 1) => f j.castSucc) ⟨i.val, h⟩)
    · have hlast : i = Fin.last (m + 1) := by
        apply Fin.ext
        exact Nat.le_antisymm (Nat.le_of_lt_succ i.isLt) (Nat.le_of_not_lt h)
      rw [hlast]
      exact minOrd_le_right _ _

theorem finMin_exists : ∀ {m : Nat} (f : Fin (m + 1) → α), ∃ i : Fin (m + 1), finMin f = f i
  | 0, f => ⟨⟨0, Nat.zero_lt_succ 0⟩, rfl⟩
  | m + 1, f => by
    unfold finMin
    rcases minOrd_eq_or (finMin (fun i : Fin (m + 1) => f i.castSucc)) (f (Fin.last (m + 1))) with hl | hr
    · rcases finMin_exists (fun i : Fin (m + 1) => f i.castSucc) with ⟨i, hi⟩
      exact ⟨i.castSucc, by rw [hl, hi]⟩
    · exact ⟨Fin.last (m + 1), hr⟩

end GroupLemmas

-- ============================================================================
-- SELF-CONTAINED LIST HELPERS & PIGEONHOLE ON Fin n
-- ============================================================================

section ListAndPigeonhole

theorem list_split_last {β : Type v} : ∀ (l : List β), l ≠ [] → ∃ pre x, l = pre ++ [x]
  | [], h => False.elim (h rfl)
  | [x], _ => ⟨[], x, rfl⟩
  | y :: z :: rest, _ => by
    rcases list_split_last (z :: rest) (by intro h; cases h) with ⟨pre, x, h⟩
    exact ⟨y :: pre, x, by rw [h]; rfl⟩

/-- Shrink a list of `Fin (n + 1)` elements all strictly less than `n` to `List (Fin n)`. -/
def shrinkFinList {n : Nat} : ∀ (xs : List (Fin (n + 1))), (∀ y ∈ xs, y.val < n) → List (Fin n)
  | [], _ => []
  | z :: zs, h => ⟨z.val, h z (List.mem_cons_self)⟩ ::
      shrinkFinList zs (fun y hy => h y (List.mem_cons_of_mem z hy))

theorem shrinkFinList_length {n : Nat} :
    ∀ (xs : List (Fin (n + 1))) (h : ∀ y ∈ xs, y.val < n),
      (shrinkFinList xs h).length = xs.length
  | [], _ => rfl
  | z :: zs, h => by
    simp only [shrinkFinList, List.length_cons]
    rw [shrinkFinList_length zs]

theorem shrinkFinList_map_castSucc {n : Nat} :
    ∀ (xs : List (Fin (n + 1))) (h : ∀ y ∈ xs, y.val < n),
      (shrinkFinList xs h).map Fin.castSucc = xs
  | [], _ => rfl
  | z :: zs, h => by
    simp only [shrinkFinList, List.map_cons]
    congr 1
    exact shrinkFinList_map_castSucc zs (fun y hy => h y (List.mem_cons_of_mem z hy))

/-- If a list of elements in `Fin n` has length `> n`, some element appears twice. -/
theorem list_has_dup_of_fin : ∀ {n : Nat} (l : List (Fin n)),
    n < l.length → ∃ (a b c : List (Fin n)) (x : Fin n), l = a ++ x :: b ++ x :: c
  | 0, [], h => by cases h
  | 0, x :: _, _ => Fin.elim0 x
  | n + 1, l, hlen => by
    let lastV : Fin (n + 1) := Fin.last n
    have split_first : ∀ (xs : List (Fin (n + 1))),
        (∃ a b, xs = a ++ lastV :: b ∧ ∀ y ∈ a, y ≠ lastV) ∨ (∀ y ∈ xs, y ≠ lastV) := by
      intro xs
      induction xs with
      | nil => right; intro y hy; cases hy
      | cons z zs ih =>
        by_cases hz : z = lastV
        · left; exact ⟨[], zs, by rw [hz]; rfl, fun y hy => by cases hy⟩
        · rcases ih with ⟨a', b', hab', hna'⟩ | hno'
          · left; refine ⟨z :: a', b', by rw [hab']; rfl, ?_⟩
            intro y hy; cases hy with
            | head => exact hz
            | tail _ hm => exact hna' y hm
          · right; intro y hy; cases hy with
            | head => exact hz
            | tail _ hm => exact hno' y hm
    rcases split_first l with ⟨a0, b0, hl0, hna0⟩ | hno_all
    · rcases split_first b0 with ⟨b1, b2, hb0, _⟩ | hnob0
      · exact ⟨a0, b1, b2, lastV, by rw [hl0, hb0]; simp [List.append_assoc]⟩
      · have hno_ab : ∀ y ∈ a0 ++ b0, y.val < n := by
          intro y hy
          have hne : y ≠ lastV := by
            rw [List.mem_append] at hy
            rcases hy with ha' | hb'
            · exact hna0 y ha'
            · exact hnob0 y hb'
          have hlt : y.val ≤ n := Nat.le_of_lt_succ y.isLt
          rcases Nat.eq_or_lt_of_le hlt with heq | hlt'
          · exact False.elim (hne (Fin.ext heq))
          · exact hlt'
        have hlen_ab : n < (a0 ++ b0).length := by
          rw [hl0, List.length_append, List.length_cons] at hlen
          rw [List.length_append]
          omega
        have hlt_s : n < (shrinkFinList (a0 ++ b0) hno_ab).length := by
          rw [shrinkFinList_length]; exact hlen_ab
        rcases list_has_dup_of_fin (shrinkFinList (a0 ++ b0) hno_ab) hlt_s with ⟨p, q, r, x, hpx⟩
        have hback := shrinkFinList_map_castSucc (a0 ++ b0) hno_ab
        let P := p.map Fin.castSucc
        let Q := q.map Fin.castSucc
        let R := r.map Fin.castSucc
        let xv := x.castSucc
        have hdecomp : a0 ++ b0 = P ++ xv :: Q ++ xv :: R := by
          rw [← hback, hpx]
          simp [P, Q, R, xv, List.map_append]
        by_cases h1 : a0.length ≤ P.length
        · have hdecomp1 : a0 ++ b0 = P ++ (xv :: Q ++ xv :: R) := by
            rw [hdecomp]; simp [List.append_assoc]
          have hb0_eq : b0 = P.drop a0.length ++ (xv :: Q ++ xv :: R) := by
            have := congrArg (List.drop a0.length) hdecomp1
            rw [List.drop_left, List.drop_append_of_le_length h1] at this
            exact this
          refine ⟨a0 ++ lastV :: P.drop a0.length, Q, R, xv, ?_⟩
          rw [hl0, hb0_eq]
          simp [List.append_assoc]
        · by_cases h2 : a0.length ≤ P.length + 1 + Q.length
          · have hgt1 : P.length + 1 ≤ a0.length := by omega
            have hdecomp2 : a0 ++ b0 = (P ++ [xv]) ++ (Q ++ xv :: R) := by
              rw [hdecomp]; simp [List.append_assoc]
            let k := a0.length - (P.length + 1)
            have hk_le : k ≤ Q.length := by omega
            have hlenP1 : (P ++ [xv]).length = P.length + 1 := by simp
            have ha0_eq : a0 = (P ++ [xv]) ++ Q.take k := by
              have := congrArg (List.take a0.length) hdecomp2
              rw [List.take_left, List.take_append, hlenP1] at this
              rw [List.take_of_length_le (by rw [hlenP1]; exact hgt1)] at this
              rw [List.take_append_of_le_length hk_le] at this
              exact this
            have hb0_eq : b0 = Q.drop k ++ xv :: R := by
              have := congrArg (List.drop a0.length) hdecomp2
              rw [List.drop_left, List.drop_append, hlenP1] at this
              rw [List.drop_of_length_le (by rw [hlenP1]; exact hgt1), List.nil_append] at this
              rw [List.drop_append_of_le_length hk_le] at this
              exact this
            refine ⟨P, Q.take k ++ lastV :: Q.drop k, R, xv, ?_⟩
            rw [hl0, ha0_eq, hb0_eq]
            simp [List.append_assoc]
          · have hgt2 : P.length + 1 + Q.length + 1 ≤ a0.length := by omega
            have hdecomp3 : a0 ++ b0 = (P ++ xv :: Q ++ [xv]) ++ R := by
              rw [hdecomp]; simp [List.append_assoc]
            let k := a0.length - (P.length + 1 + Q.length + 1)
            have hlenPQ : (P ++ xv :: Q ++ [xv]).length = P.length + 1 + Q.length + 1 := by
              simp [List.length_append]; omega
            have ha0_eq : a0 = (P ++ xv :: Q ++ [xv]) ++ R.take k := by
              have := congrArg (List.take a0.length) hdecomp3
              rw [List.take_left, List.take_append, hlenPQ] at this
              rw [List.take_of_length_le (by rw [hlenPQ]; exact hgt2)] at this
              exact this
            have hb0_eq : b0 = R.drop k := by
              have := congrArg (List.drop a0.length) hdecomp3
              rw [List.drop_left, List.drop_append, hlenPQ] at this
              rw [List.drop_of_length_le (by rw [hlenPQ]; exact hgt2), List.nil_append] at this
              exact this
            refine ⟨P, Q, R.take k ++ lastV :: R.drop k, xv, ?_⟩
            rw [hl0, ha0_eq, hb0_eq]
            simp [List.append_assoc]
    · have hno_l : ∀ y ∈ l, y.val < n := by
        intro y hy
        have hne := hno_all y hy
        have hlt : y.val ≤ n := Nat.le_of_lt_succ y.isLt
        rcases Nat.eq_or_lt_of_le hlt with heq | hlt'
        · exact False.elim (hne (Fin.ext heq))
        · exact hlt'
      have hlt_sl : n < (shrinkFinList l hno_l).length := by
        rw [shrinkFinList_length]; omega
      rcases list_has_dup_of_fin (shrinkFinList l hno_l) hlt_sl with ⟨p, q, r, x, hpx⟩
      have hback := shrinkFinList_map_castSucc l hno_l
      refine ⟨p.map Fin.castSucc, q.map Fin.castSucc, r.map Fin.castSucc, x.castSucc, ?_⟩
      rw [← hback, hpx]
      simp [List.map_append]

end ListAndPigeonhole

-- ============================================================================
-- PART 1: EXACT SOFTMAX-TO-DIRECTED-METRIC REPAIR MINIMAX DUALITY
-- ============================================================================

section MetricRepair

variable {α : Type u} [LinOrdAddGroup α]
open LinOrdAddGroup

/-- A directed pseudometric on a type V. -/
structure DirectedPseudometric (V : Type v) (α : Type u) [LinOrdAddGroup α] where
  d : V → V → α
  diag_zero : ∀ i, d i i = 0
  nonneg : ∀ i j, (0 : α) ≤ d i j
  tri : ∀ i j k, d i k ≤ d i j + d j k

/-- Row-oscillation bound: for every row i and columns j, k, r(i,j) - r(i,k) ≤ ε. -/
def RowOscLe {V : Type v} (L : V → V → α) (m : DirectedPseudometric V α) (b : V → α) (ε : α) : Prop :=
  ∀ i j k, (L i j + m.d i j - b j) - (L i k + m.d i k - b k) ≤ ε

/-- Self-calibrated cost matrix c(i,j) = L(i,i) - L(i,j). -/
def calibCost {V : Type v} (L : V → V → α) (i j : V) : α :=
  L i i - L i j

theorem calibCost_diag {V : Type v} (L : V → V → α) (i : V) : calibCost L i i = 0 :=
  sub_self_eq_zero (L i i)

/-- Cost of a walk starting at s and visiting the vertices in `vs`. -/
def walkCost {V : Type v} (c : V → V → α) : V → List V → α
  | _, [] => 0
  | s, v :: rest => c s v + walkCost c v rest

/-- Final vertex of a walk starting at s and visiting `vs`. -/
def walkEnd {V : Type v} : V → List V → V
  | s, [] => s
  | _, v :: rest => walkEnd v rest

theorem walkCost_append {V : Type v} (c : V → V → α) (s : V) (vs ws : List V) :
    walkCost c s (vs ++ ws) = walkCost c s vs + walkCost c (walkEnd s vs) ws := by
  induction vs generalizing s with
  | nil => simp [walkCost, walkEnd, zero_add]
  | cons v rest ih =>
    simp only [List.cons_append, walkCost, walkEnd]
    rw [ih v, add_assoc]

theorem walkEnd_append {V : Type v} (s : V) (vs ws : List V) :
    walkEnd s (vs ++ ws) = walkEnd (walkEnd s vs) ws := by
  induction vs generalizing s with
  | nil => rfl
  | cons v rest ih => exact ih v

/-- Algebraic helper: telescoping potential sum. -/
theorem potential_tri_alg (d1 d2 p1 p2 p3 : α) :
    (d1 + p1 - p2) + (d2 + p2 - p3) = (d1 + d2) + p1 - p3 := by
  rw [sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg]
  have h1 : (d1 + p1 + -p2) + (d2 + p2 + -p3) = (d1 + d2 + p1 + -p3) + (-p2 + p2) := by ac_rfl
  rw [h1, neg_add_cancel, add_zero]

/-- Potentials telescope along any walk: D(i,j) = d(i,j) + b(i) - b(j) satisfies triangle inequality. -/
theorem directed_walk_tri {V : Type v} (m : DirectedPseudometric V α) (b : V → α)
    (s : V) (vs : List V) :
    m.d s (walkEnd s vs) + b s - b (walkEnd s vs) ≤
      walkCost (fun u v => m.d u v + b u - b v) s vs := by
  induction vs generalizing s with
  | nil =>
    simp only [walkEnd, walkCost, m.diag_zero, zero_add, sub_self_eq_zero]
    exact le_refl 0
  | cons v rest ih =>
    simp only [walkEnd, walkCost]
    have h1 := ih v
    have htri := m.tri s v (walkEnd v rest)
    have h2 : m.d s (walkEnd v rest) + b s - b (walkEnd v rest) ≤
        (m.d s v + b s - b v) + (m.d v (walkEnd v rest) + b v - b (walkEnd v rest)) := by
      rw [potential_tri_alg]
      exact sub_le_sub_right (add_le_add_right htri (b s)) (b (walkEnd v rest))
    exact le_trans h2 (add_le_add_left h1 _)

/-- Helper identity relating D(i,j) - c(i,j) to residual differences. -/
theorem calib_residual_identity {V : Type v} (L : V → V → α)
    (m : DirectedPseudometric V α) (b : V → α) (i j : V) :
    (m.d i j + b i - b j) - calibCost L i j =
      (L i j + m.d i j - b j) - (L i i + m.d i i - b i) := by
  unfold calibCost
  rw [m.diag_zero, add_zero]
  rw [sub_eq_add_neg (m.d i j + b i - b j) (L i i - L i j), neg_sub (L i i) (L i j)]
  rw [sub_eq_add_neg (L i j + m.d i j - b j) (L i i - b i), neg_sub (L i i) (b i)]
  rw [sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg]
  ac_rfl

/-- Helper bound for the tail of a walk: each step contributes ≤ ε. -/
theorem tail_diff_bound {V : Type v} (L : V → V → α)
    (m : DirectedPseudometric V α) (b : V → α) {ε : α}
    (hosc : RowOscLe L m b ε) (s : V) (vs : List V) :
    walkCost (fun u v => m.d u v + b u - b v) s vs - walkCost (calibCost L) s vs ≤
      nsmul vs.length ε := by
  induction vs generalizing s with
  | nil =>
    simp only [walkCost, List.length_nil, nsmul, sub_self_eq_zero]
    exact le_refl 0
  | cons v rest ih =>
    simp only [walkCost, List.length_cons, nsmul_succ]
    have hstep : (m.d s v + b s - b v) - calibCost L s v ≤ ε := by
      rw [calib_residual_identity]
      exact hosc s v s
    have htail := ih v
    have hsum := add_le_add htail hstep
    have hrearr : ∀ A B C D : α, (A + B) - (C + D) = (B - D) + (A - C) := fun A B C D => by
      rw [sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, neg_add C D]
      ac_rfl
    rw [hrearr]
    exact hsum

/--
**Theorem 1.1a (Exact Lower Bound / Soundness of Directed-Metric Repair).**
For ANY directed pseudometric `m` and key bias `b` achieving row oscillation `≤ ε`
on log-probability matrix `L`, and ANY nonempty walk `i_0 → v_1 → ... → v_k`
(`k = (v :: rest).length ≥ 1`),
    `calibCost L i_0 i_k - walkCost (calibCost L) i_0 (v :: rest) ≤ k · ε`.
-/
theorem repair_lower_bound {V : Type v} (L : V → V → α)
    (m : DirectedPseudometric V α) (b : V → α) {ε : α}
    (hosc : RowOscLe L m b ε) (s v : V) (rest : List V) :
    calibCost L s (walkEnd v rest) - walkCost (calibCost L) s (v :: rest) ≤
      nsmul (v :: rest).length ε := by
  let t := walkEnd v rest
  let D := fun u w => m.d u w + b u - b w
  have htri : D s t ≤ walkCost D s (v :: rest) := directed_walk_tri m b s (v :: rest)
  have hfirst : (D s v - calibCost L s v) - (D s t - calibCost L s t) ≤ ε := by
    change ((m.d s v + b s - b v) - calibCost L s v) - ((m.d s t + b s - b t) - calibCost L s t) ≤ ε
    rw [calib_residual_identity L m b s v, calib_residual_identity L m b s t]
    have hcancel : ∀ x y z : α, (x - z) - (y - z) = x - y := fun x y z => by
      rw [sub_eq_add_neg (x - z) (y - z), neg_sub y z, sub_add_sub_cancel x z y]
    rw [hcancel]
    exact hosc s v t
  have htail : walkCost D v rest - walkCost (calibCost L) v rest ≤ nsmul rest.length ε :=
    tail_diff_bound L m b hosc v rest
  have hcomb := add_le_add htail hfirst
  have halg : ∀ A B C E F G : α,
      (B - E) + ((A - C) - (F - G)) = ((A + B) - F) + (G - (C + E)) := fun A B C E F G => by
    rw [sub_eq_add_neg B E, sub_eq_add_neg A C, sub_eq_add_neg (A + -C) (F - G), neg_sub F G,
        sub_eq_add_neg G F, sub_eq_add_neg (A + B) F, sub_eq_add_neg G (C + E), neg_add C E]
    ac_rfl
  have hrew : (walkCost D v rest - walkCost (calibCost L) v rest) +
      ((D s v - calibCost L s v) - (D s t - calibCost L s t)) =
      (walkCost D s (v :: rest) - D s t) +
      (calibCost L s t - walkCost (calibCost L) s (v :: rest)) := by
    simp only [walkCost]
    exact halg (D s v) (walkCost D v rest) (calibCost L s v) (walkCost (calibCost L) v rest) (D s t) (calibCost L s t)
  rw [hrew] at hcomb
  have hnonneg : (0 : α) ≤ walkCost D s (v :: rest) - D s t := sub_nonneg_of_le htri
  have hdrop : calibCost L s t - walkCost (calibCost L) s (v :: rest) ≤
      (walkCost D s (v :: rest) - D s t) +
      (calibCost L s t - walkCost (calibCost L) s (v :: rest)) := by
    have h := add_le_add_right hnonneg (calibCost L s t - walkCost (calibCost L) s (v :: rest))
    rw [zero_add] at h
    exact h
  rw [List.length_cons, nsmul_succ]
  exact le_trans hdrop hcomb

-- ----------------------------------------------------------------------------
-- Converse: Dedup walk, Bellman-Ford shortest-path closure, Johnson potentials
-- ----------------------------------------------------------------------------

/-- Shifted edge weight w(i,j) = 0 if i = j else c(i,j) + ε. -/
def shiftedWeight {V : Type v} [DecidableEq V] (c : V → V → α) (ε : α) (i j : V) : α :=
  if i = j then 0 else c i j + ε

/-- Walk defect bound hypothesis: every nonempty walk has defect ≤ length · ε. -/
def WalkDefectBound {V : Type v} (c : V → V → α) (ε : α) : Prop :=
  ∀ (s v : V) (rest : List V),
    c s (walkEnd v rest) - walkCost c s (v :: rest) ≤ nsmul (v :: rest).length ε

/-- Remove consecutive self-loops from a walk without changing its endpoint. -/
def dedupWalk {V : Type v} [DecidableEq V] : V → List V → List V
  | _, [] => []
  | s, v :: rest => if s = v then dedupWalk s rest else v :: dedupWalk v rest

theorem dedupWalk_end {V : Type v} [DecidableEq V] (s : V) (vs : List V) :
    walkEnd s (dedupWalk s vs) = walkEnd s vs := by
  induction vs generalizing s with
  | nil => rfl
  | cons v rest ih =>
    simp only [dedupWalk, walkEnd]
    by_cases h : s = v
    · simp only [h, ↓reduceIte]; exact ih v
    · simp only [h, ↓reduceIte, walkEnd]; exact ih v

theorem shiftedWeight_walkCost_eq_dedup {V : Type v} [DecidableEq V] (c : V → V → α) (ε : α)
    (s : V) (vs : List V) :
    walkCost (shiftedWeight c ε) s vs =
      walkCost c s (dedupWalk s vs) + nsmul (dedupWalk s vs).length ε := by
  induction vs generalizing s with
  | nil => simp [dedupWalk, walkCost, nsmul, add_zero]
  | cons v rest ih =>
    simp only [walkCost, dedupWalk, shiftedWeight]
    by_cases h : s = v
    · simp only [h, ↓reduceIte, zero_add]
      exact ih v
    · simp only [h, ↓reduceIte, walkCost, List.length_cons, nsmul_succ]
      rw [ih v]
      ac_rfl

/-- Every walk's shifted weight is ≥ the direct calibrated cost c(s, end). -/
theorem shifted_walk_ge_direct {V : Type v} [DecidableEq V] {c : V → V → α}
    (hdiag : ∀ i, c i i = 0) {ε : α}
    (hbound : WalkDefectBound c ε) (s : V) (vs : List V) :
    c s (walkEnd s vs) ≤ walkCost (shiftedWeight c ε) s vs := by
  rw [shiftedWeight_walkCost_eq_dedup, ← dedupWalk_end s vs]
  cases h : dedupWalk s vs with
  | nil =>
    simp only [walkEnd, walkCost, List.length_nil, nsmul, add_zero, hdiag]
    exact le_refl 0
  | cons v rest =>
    have hb := hbound s v rest
    have h2 := le_add_of_sub_le hb
    rw [add_comm] at h2
    exact h2

/-- In particular, every closed cycle has nonnegative shifted weight! -/
theorem shifted_cycle_nonneg {V : Type v} [DecidableEq V] {c : V → V → α}
    (hdiag : ∀ i, c i i = 0) {ε : α}
    (hbound : WalkDefectBound c ε) (s : V) (vs : List V) (hend : walkEnd s vs = s) :
    (0 : α) ≤ walkCost (shiftedWeight c ε) s vs := by
  have h := shifted_walk_ge_direct hdiag hbound s vs
  rw [hend, hdiag] at h
  exact h

/-- Shorten any walk on `Fin n` to length `≤ n` without increasing cost when cycles are nonnegative. -/
theorem shorten_walk {n : Nat} {w : Fin n → Fin n → α}
    (hcyc : ∀ s vs, walkEnd s vs = s → (0 : α) ≤ walkCost w s vs)
    (s : Fin n) (vs : List (Fin n)) :
    ∃ ws : List (Fin n), ws.length ≤ n ∧ walkEnd s ws = walkEnd s vs ∧
      walkCost w s ws ≤ walkCost w s vs := by
  suffices h : ∀ (k : Nat) (vs : List (Fin n)), vs.length ≤ k →
      ∃ ws : List (Fin n), ws.length ≤ n ∧ walkEnd s ws = walkEnd s vs ∧
        walkCost w s ws ≤ walkCost w s vs from
    h vs.length vs (Nat.le_refl _)
  intro k
  induction k with
  | zero =>
    intro vs hlen
    exact ⟨vs, Nat.le_trans hlen (Nat.zero_le n), rfl, le_refl _⟩
  | succ k ih =>
    intro vs hlen
    by_cases hle : vs.length ≤ n
    · exact ⟨vs, hle, rfl, le_refl _⟩
    · have hgt : n < (s :: vs).length := by simp; omega
      rcases list_has_dup_of_fin (s :: vs) hgt with ⟨a, b, c, x, hdup⟩
      cases a with
      | nil =>
        have hdup' : s :: vs = x :: (b ++ x :: c) := by simpa [List.append_assoc] using hdup
        injection hdup' with hsx hvs
        subst hsx
        have hlen_c : c.length ≤ k := by
          have : vs.length = b.length + 1 + c.length := by rw [hvs]; simp [List.length_append]; omega
          omega
        have hend_bx : walkEnd s (b ++ [s]) = s := by rw [walkEnd_append]; rfl
        have hvs_eq : vs = (b ++ [s]) ++ c := by rw [hvs]; simp [List.append_assoc]
        have hend_c : walkEnd s c = walkEnd s vs := by rw [hvs_eq, walkEnd_append, hend_bx]
        have hcost_c : walkCost w s c ≤ walkCost w s vs := by
          rw [hvs_eq, walkCost_append, hend_bx]
          have h0 := hcyc s (b ++ [s]) hend_bx
          have h1 := add_le_add_right h0 (walkCost w s c)
          rw [zero_add] at h1
          exact h1
        rcases ih c hlen_c with ⟨ws, hws_len, hws_end, hws_cost⟩
        exact ⟨ws, hws_len, by rw [hws_end, hend_c], le_trans hws_cost hcost_c⟩
      | cons s0 a' =>
        have hdup' : s :: vs = s0 :: (a' ++ x :: b ++ x :: c) := by simpa [List.append_assoc] using hdup
        injection hdup' with hss hvs
        subst hss
        let vs' := a' ++ x :: c
        have hlen_vs' : vs'.length ≤ k := by
          have h1 : vs.length = a'.length + 1 + b.length + 1 + c.length := by
            rw [hvs]; simp [List.length_append]; omega
          have h2 : vs'.length = a'.length + 1 + c.length := by
            simp [vs', List.length_append]; omega
          omega
        let ax := a' ++ [x]
        let bx := b ++ [x]
        have hvs_eq : vs = ax ++ (bx ++ c) := by rw [hvs]; simp [ax, bx, List.append_assoc]
        have hvs'_eq : vs' = ax ++ c := by simp [vs', ax, List.append_assoc]
        have hend_ax : walkEnd s ax = x := by simp only [ax, walkEnd_append]; rfl
        have hend_bx : walkEnd x bx = x := by simp only [bx, walkEnd_append]; rfl
        have hend_vs' : walkEnd s vs' = walkEnd s vs := by
          rw [hvs'_eq, hvs_eq]
          rw [walkEnd_append s ax c, walkEnd_append s ax (bx ++ c), hend_ax, walkEnd_append x bx c, hend_bx]
        have hcost_vs' : walkCost w s vs' ≤ walkCost w s vs := by
          rw [hvs'_eq, hvs_eq]
          rw [walkCost_append w s ax c, walkCost_append w s ax (bx ++ c), hend_ax, walkCost_append w x bx c, hend_bx]
          have h0 := hcyc x bx hend_bx
          have h1 := add_le_add_right h0 (walkCost w x c)
          rw [zero_add] at h1
          exact add_le_add_left h1 _
        rcases ih vs' hlen_vs' with ⟨ws, hws_len, hws_end, hws_cost⟩
        exact ⟨ws, hws_len, by rw [hws_end, hend_vs'], le_trans hws_cost hcost_vs'⟩

/-- Bellman-Ford DP: minimum cost of a walk of length `k + 1` from `i` to `j`. -/
noncomputable def bfDist {m : Nat} (w : Fin (m + 1) → Fin (m + 1) → α) :
    Nat → Fin (m + 1) → Fin (m + 1) → α
  | 0, i, j => w i j
  | k + 1, i, j => finMin (fun u : Fin (m + 1) => bfDist w k i u + w u j)

/-- `bfDist w k i j` is attained by some walk of length `k + 1` from `i` to `j`. -/
theorem bfDist_attained {m : Nat} (w : Fin (m + 1) → Fin (m + 1) → α) :
    ∀ (k : Nat) (i j : Fin (m + 1)),
      ∃ vs : List (Fin (m + 1)), vs.length = k + 1 ∧ walkEnd i vs = j ∧
        walkCost w i vs = bfDist w k i j
  | 0, i, j => ⟨[j], rfl, rfl, by simp [walkCost, bfDist, add_zero]⟩
  | k + 1, i, j => by
    unfold bfDist
    rcases finMin_exists (fun u : Fin (m + 1) => bfDist w k i u + w u j) with ⟨u, hu⟩
    rcases bfDist_attained w k i u with ⟨vs, hlen, hend, hcost⟩
    refine ⟨vs ++ [j], by simp [hlen], by rw [walkEnd_append, hend]; rfl, ?_⟩
    rw [walkCost_append, hend, hcost, hu]
    simp [walkCost, add_zero]

/-- `bfDist w k i j` is `≤` the cost of EVERY walk of length `k + 1` from `i` to `j`. -/
theorem bfDist_le_walk_exact {m : Nat} (w : Fin (m + 1) → Fin (m + 1) → α) :
    ∀ (k : Nat) (i : Fin (m + 1)) (vs : List (Fin (m + 1))),
      vs.length = k + 1 → bfDist w k i (walkEnd i vs) ≤ walkCost w i vs
  | 0, i, [j], _ => by simp [walkEnd, walkCost, bfDist, add_zero, le_refl]
  | 0, _, [], h => by cases h
  | 0, _, _ :: _ :: _, h => by cases h
  | k + 1, i, vs, hlen => by
    have hne : vs ≠ [] := by intro h; rw [h] at hlen; cases hlen
    rcases list_split_last vs hne with ⟨pre, j, hsplit⟩
    have hpre_len : pre.length = k + 1 := by
      have := congrArg List.length hsplit
      simp [hlen] at this
      exact this.symm
    have hend : walkEnd i vs = j := by rw [hsplit, walkEnd_append]; rfl
    rw [hend, hsplit, walkCost_append]
    let u := walkEnd i pre
    have ih := bfDist_le_walk_exact w k i pre hpre_len
    unfold bfDist
    have hstep : finMin (fun x => bfDist w k i x + w x j) ≤ bfDist w k i u + w u j :=
      finMin_le (fun x => bfDist w k i x + w x j) u
    have hlast : walkCost w u [j] = w u j := by simp [walkCost, add_zero]
    rw [hlast]
    exact le_trans hstep (add_le_add_right ih (w u j))

/-- Padding a walk with zero-weight self-loops at the endpoint preserves cost and endpoint. -/
theorem bfDist_le_walk_le {m : Nat} {w : Fin (m + 1) → Fin (m + 1) → α}
    (hdiag : ∀ i, w i i = 0) (k : Nat) (i : Fin (m + 1)) (vs : List (Fin (m + 1)))
    (hlen : vs.length ≤ k + 1) :
    bfDist w k i (walkEnd i vs) ≤ walkCost w i vs := by
  let j := walkEnd i vs
  let pad := List.replicate (k + 1 - vs.length) j
  have hpad_end : ∀ (r : Nat), walkEnd j (List.replicate r j) = j := by
    intro r; induction r with
    | zero => rfl
    | succ r ih => exact ih
  have hpad_cost : ∀ (r : Nat), walkCost w j (List.replicate r j) = 0 := by
    intro r; induction r with
    | zero => rfl
    | succ r ih => simp [List.replicate_succ, walkCost, hdiag, zero_add, ih]
  have hvs_pad_len : (vs ++ pad).length = k + 1 := by simp [pad]; omega
  have hvs_pad_end : walkEnd i (vs ++ pad) = j := by rw [walkEnd_append]; exact hpad_end _
  have hvs_pad_cost : walkCost w i (vs ++ pad) = walkCost w i vs := by
    rw [walkCost_append, hpad_cost, add_zero]
  have h := bfDist_le_walk_exact w k i (vs ++ pad) hvs_pad_len
  rw [hvs_pad_end, hvs_pad_cost] at h
  exact h

/--
**Theorem 1.1b (Exact Constructive Achievability via Bellman-Ford & Johnson Potentials).**
On any finite nonempty index set `Fin (m + 1)`, if `ε ≥ 0` satisfies the walk defect
bound `WalkDefectBound (calibCost L) ε`, then there exist a valid nonnegative directed
pseudometric `pm` and key bias `b` with `RowOscLe L pm b ε`.
-/
theorem repair_achievable {m : Nat} (L : Fin (m + 1) → Fin (m + 1) → α)
    {ε : α} (hε : (0 : α) ≤ ε)
    (hbound : WalkDefectBound (calibCost L) ε) :
    ∃ (pm : DirectedPseudometric (Fin (m + 1)) α) (b : Fin (m + 1) → α),
      RowOscLe L pm b ε := by
  let c := calibCost L
  have hc_diag : ∀ i, c i i = 0 := calibCost_diag L
  let w := shiftedWeight c ε
  have hw_diag : ∀ i, w i i = 0 := fun i => by simp [w, shiftedWeight]
  have hcyc : ∀ s vs, walkEnd s vs = s → (0 : α) ≤ walkCost w s vs :=
    fun s vs hend => shifted_cycle_nonneg hc_diag hbound s vs hend
  let D : Fin (m + 1) → Fin (m + 1) → α := bfDist w m
  have hD_le_any : ∀ i vs, D i (walkEnd i vs) ≤ walkCost w i vs := by
    intro i vs
    rcases shorten_walk hcyc i vs with ⟨ws, hws_len, hws_end, hws_cost⟩
    have hbf := bfDist_le_walk_le hw_diag m i ws hws_len
    rw [hws_end] at hbf
    exact le_trans hbf hws_cost
  have hc_le_D : ∀ i j, c i j ≤ D i j := by
    intro i j
    rcases bfDist_attained w m i j with ⟨vs, _, hend, hcost⟩
    change c i j ≤ bfDist w m i j
    rw [← hcost, ← hend]
    exact shifted_walk_ge_direct hc_diag hbound i vs
  have hD_le_c_eps : ∀ i j, D i j ≤ c i j + ε := by
    intro i j
    have h1 := hD_le_any i [j]
    simp only [walkEnd, walkCost, add_zero] at h1
    by_cases hij : i = j
    · subst hij
      have h0 : w i i = 0 := hw_diag i
      rw [h0] at h1
      rw [hc_diag i, zero_add]
      exact le_trans h1 hε
    · have hw : w i j = c i j + ε := by simp [w, shiftedWeight, hij]
      rw [hw] at h1
      exact h1
  have hD_diag : ∀ i, D i i = 0 := by
    intro i
    have hlo : (0 : α) ≤ D i i := by rw [← hc_diag i]; exact hc_le_D i i
    have hhi : D i i ≤ 0 := hD_le_any i []
    exact le_antisymm hhi hlo
  have hD_tri : ∀ i j k, D i k ≤ D i j + D j k := by
    intro i j k
    rcases bfDist_attained w m i j with ⟨vs1, _, hend1, hcost1⟩
    rcases bfDist_attained w m j k with ⟨vs2, _, hend2, hcost2⟩
    have hcat := hD_le_any i (vs1 ++ vs2)
    rw [walkEnd_append, hend1, hend2, walkCost_append, hend1, hcost1, hcost2] at hcat
    exact hcat
  let p : Fin (m + 1) → α := fun j => finMin (fun s => D s j)
  let b : Fin (m + 1) → α := fun i => -(p i)
  let d : Fin (m + 1) → Fin (m + 1) → α := fun i j => D i j + p i - p j
  have hd_diag : ∀ i, d i i = 0 := fun i => by simp only [d, hD_diag, zero_add, sub_self_eq_zero]
  have hd_nonneg : ∀ i j, (0 : α) ≤ d i j := by
    intro i j
    rcases finMin_exists (fun s => D s i) with ⟨s0, hs0⟩
    have hpj : p j ≤ D s0 j := finMin_le (fun s => D s j) s0
    have htri := hD_tri s0 i j
    have hpi : D s0 i = p i := hs0.symm
    rw [hpi] at htri
    have hle : p j ≤ D i j + p i := by
      rw [add_comm (D i j) (p i)]
      exact le_trans hpj htri
    exact sub_nonneg_of_le hle
  have hd_tri : ∀ i j k, d i k ≤ d i j + d j k := by
    intro i j k
    simp only [d]
    rw [potential_tri_alg]
    exact sub_le_sub_right (add_le_add_right (hD_tri i j k) (p i)) (p k)
  let pm : DirectedPseudometric (Fin (m + 1)) α := ⟨d, hd_diag, hd_nonneg, hd_tri⟩
  refine ⟨pm, b, ?_⟩
  intro i j k
  have hres : ∀ u, (L i u + d i u - b u) = (L i i + p i) + (D i u - c i u) := by
    intro u
    simp only [d, b, c, calibCost]
    rw [sub_eq_add_neg (L i u + (D i u + p i - p u)) (-p u), neg_neg_eq]
    rw [sub_eq_add_neg (D i u + p i) (p u)]
    rw [sub_eq_add_neg (D i u) (L i i - L i u), neg_sub (L i i) (L i u), sub_eq_add_neg (L i u) (L i i)]
    have hL : L i u + (D i u + p i + -p u) + p u = (L i u + D i u + p i) + (-p u + p u) := by ac_rfl
    have hR : (L i i + p i) + (D i u + (L i u + -L i i)) = (L i u + D i u + p i) + (-L i i + L i i) := by ac_rfl
    rw [hL, hR, neg_add_cancel, neg_add_cancel]
  rw [hres j, hres k]
  have hcancel : ∀ K0 X Y : α, (K0 + X) - (K0 + Y) = X - Y := fun K0 X Y => by
    rw [sub_eq_add_neg (K0 + X) (K0 + Y), neg_add K0 Y, sub_eq_add_neg X Y]
    have h1 : K0 + X + (-K0 + -Y) = (X + -Y) + (-K0 + K0) := by ac_rfl
    rw [h1, neg_add_cancel, add_zero]
  rw [hcancel]
  have hX : D i j - c i j ≤ ε := by
    have := hD_le_c_eps i j
    rw [add_comm (c i j) ε] at this
    exact sub_le_of_le_add this
  have hY : (0 : α) ≤ D i k - c i k := sub_nonneg_of_le (hc_le_D i k)
  have hdiff := sub_le_sub hX hY
  rw [sub_eq_add_neg ε 0] at hdiff
  have hneg0 : -(0 : α) = 0 := by
    have h0 := neg_add_cancel (0 : α)
    rw [add_zero] at h0
    exact h0
  rw [hneg0, add_zero] at hdiff
  exact hdiff

end MetricRepair

-- ============================================================================
-- PART 2: EXACT-1-FORM RANDERS GAUGE ZERO-CIRCULATION OBSTRUCTION
-- ============================================================================

section RandersCirculation

variable {α : Type u} [LinOrdAddGroup α]
open LinOrdAddGroup

/-- Exact-1-form Randers gauge perturbation: d_f(x, y) = d_0(x, y) + f(y) - f(x). -/
def randersGauge {V : Type v} (d0 : V → V → α) (f : V → α) (x y : V) : α :=
  d0 x y + f y - f x

/-- Antisymmetric edge circulation along a walk: Σ (d(u, v) - d(v, u)). -/
def walkCirculation {V : Type v} (d : V → V → α) : V → List V → α
  | _, [] => 0
  | s, v :: rest => (d s v - d v s) + walkCirculation d v rest

/-- Along any walk from s to t, exact-1-form Randers circulation telescopes to 2(f(t) - f(s)). -/
theorem randers_walk_circulation_telescope {V : Type v} {d0 : V → V → α}
    (hsym : ∀ x y, d0 x y = d0 y x) (f : V → α) (s : V) (vs : List V) :
    walkCirculation (randersGauge d0 f) s vs =
      (f (walkEnd s vs) - f s) + (f (walkEnd s vs) - f s) := by
  induction vs generalizing s with
  | nil => simp [walkCirculation, walkEnd, sub_self_eq_zero, add_zero]
  | cons v rest ih =>
    simp only [walkCirculation, walkEnd]
    rw [ih v]
    have hstep : randersGauge d0 f s v - randersGauge d0 f v s = (f v - f s) + (f v - f s) := by
      unfold randersGauge
      rw [hsym v s]
      rw [sub_eq_add_neg (d0 s v + f v - f s) (d0 s v + f s - f v)]
      rw [sub_eq_add_neg (d0 s v + f v) (f s), sub_eq_add_neg (d0 s v + f s) (f v)]
      rw [neg_add (d0 s v + f s) (-f v), neg_neg_eq (f v), neg_add (d0 s v) (f s)]
      rw [sub_eq_add_neg (f v) (f s)]
      have hre : (d0 s v + f v + -f s) + ((-d0 s v + -f s) + f v) =
          (f v + -f s) + (f v + -f s) + (-d0 s v + d0 s v) := by ac_rfl
      rw [hre, neg_add_cancel, add_zero]
    rw [hstep]
    have hAB : (f v - f s) + (f (walkEnd v rest) - f v) = f (walkEnd v rest) - f s := by
      rw [add_comm]
      exact sub_add_sub_cancel (f (walkEnd v rest)) (f v) (f s)
    have hpair : ∀ A B : α, (A + A) + (B + B) = (A + B) + (A + B) := fun A B => by ac_rfl
    rw [hpair, hAB]

/--
**Theorem 1.2 (Exact-1-Form Randers Zero-Circulation Obstruction).**
Any directed metric obtained from a symmetric metric `d0` by an exact-1-form Randers
potential perturbation `d_f(x, y) = d0(x, y) + f(y) - f(x)` has identically ZERO
antisymmetric circulation around every closed cycle.
-/
theorem randers_cycle_circulation_zero {V : Type v} {d0 : V → V → α}
    (hsym : ∀ x y, d0 x y = d0 y x) (f : V → α) (s : V) (vs : List V)
    (hclosed : walkEnd s vs = s) :
    walkCirculation (randersGauge d0 f) s vs = 0 := by
  rw [randers_walk_circulation_telescope hsym f s vs, hclosed, sub_self_eq_zero, add_zero]

end RandersCirculation

-- ============================================================================
-- PART 3: SHARP PRODUCT-FORMULA TWO-ERROR RIGIDITY THRESHOLD
-- ============================================================================

section TwoErrorRigidity

/--
**Theorem 1.3a (Product-Formula Two-Error Rigidity Threshold).**
Represent a dyadic rational residual `r = z / 2^b` by its integer numerator `z : Int`.
If modular verification certifies `2^q ∣ z` (i.e. `2^b r ≡ 0 (mod 2^q)`) AND
archimedean certification bounds `|r| < 2^(q - b)` (equivalently `z.natAbs < 2^q`),
then `z = 0` (exact zero residual).
-/
theorem two_error_rigidity_zero (q : Nat) (z : Int)
    (hmod : (2 ^ q : Int) ∣ z) (harch : z.natAbs < 2 ^ q) :
    z = 0 := by
  rcases hmod with ⟨k, hk⟩
  by_cases hkz : k = 0
  · rw [hk, hkz, Int.mul_zero]
  · have hknz : 1 ≤ k.natAbs := by
      have : k.natAbs ≠ 0 := fun h => hkz (Int.natAbs_eq_zero.mp h)
      omega
    have habs : z.natAbs = (2 ^ q) * k.natAbs := by
      rw [hk, Int.natAbs_mul]
      have h2q : ((2 ^ q : Int)).natAbs = 2 ^ q := Int.natAbs_natCast (2 ^ q)
      rw [h2q]
    have hge : 2 ^ q ≤ z.natAbs := by
      rw [habs]
      have hmul := Nat.mul_le_mul_left (2 ^ q) hknz
      simpa using hmul
    omega

/--
**Theorem 1.3b (Sharpness of the Threshold).**
At the boundary `z.natAbs = 2^q` (i.e. `|r| = 2^(q - b)`), there exists a nonzero
integer `z = 2^q` satisfying `2^q ∣ z` and `z.natAbs = 2^q`.
-/
theorem two_error_rigidity_sharp (q : Nat) :
    ∃ z : Int, (2 ^ q : Int) ∣ z ∧ z.natAbs = 2 ^ q ∧ z ≠ 0 := by
  refine ⟨((2 ^ q : Nat) : Int), ⟨1, by simp⟩, Int.natAbs_natCast (2 ^ q), ?_⟩
  have hpos : 0 < 2 ^ q := Nat.pow_pos (by decide : 0 < 2)
  intro h
  have h0 : (((2 ^ q : Nat) : Int)).natAbs = 0 := by rw [h]; rfl
  rw [Int.natAbs_natCast] at h0
  omega

end TwoErrorRigidity

-- Axiom audit checks (verified during `lake build`):
#print axioms repair_lower_bound
#print axioms repair_achievable
#print axioms randers_cycle_circulation_zero
#print axioms two_error_rigidity_zero
#print axioms two_error_rigidity_sharp

end MathFrontier.DirectedMetricRepair
