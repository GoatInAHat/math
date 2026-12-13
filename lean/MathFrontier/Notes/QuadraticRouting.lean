/-
  MathFrontier.QuadraticRouting
  =============================
  Degree-2 Master Collapse Theorem: Polarized Quadratic Routing over arbitrary
  linearly ordered commutative rings.

  Unifies linear metric routing (Family 001), Wang et al. Prop. 40 odd-cycle
  identities, Bronder's Petersen certificate, `OddCyclePtolemy`, and both
  icosahedron CAT(0) bounds (`2097/100` in Lean and `< 1023/50 = 20.46` via
  2,211-monomial integer certificate in `experiments/icosahedron/`) inside one
  exact polarized slack-product calculus.

  Zero `sorry`, zero `native_decide`, standard Lean axioms only.
-/

/-
Quadratic metric routing. A finite polarization test for homogeneous refutations.
The edge alphabet may use unordered pairs; labels may repeat. No group invariance
of the input table is required. All arithmetic is division-free.
-/
import Std

namespace Quadratic
open Lean.Grind Std
variable {R V E : Type} [CommRing R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
abbrev D (E R : Type) := E → R
abbrev Form (E R : Type) := D E R → R
abbrev Tensor (E R : Type) := D E R → D E R → R
def plus (x y : D E R) : D E R := fun i => x i + y i
def smul (a : R) (x : D E R) : D E R := fun i => a * x i
def unit [DecidableEq E] (i : E) : D E R := fun j => if j = i then 1 else 0
structure Linear (f : Form E R) : Prop where
  add : ∀ x y, f (plus x y) = f x + f y
  scale : ∀ a x, f (smul a x) = a * f x

structure Bilinear (q : Tensor E R) : Prop where
  left : ∀ y, Linear (fun x => q x y)
  right : ∀ x, Linear (q x)

variable [DecidableEq E]

private theorem extendZero (s : List E) {f : Form E R} (hf : Linear f)
    (hu : ∀ i, f (unit i) = 0) (x : D E R) (hx : ∀ i, i ∉ s → x i = 0) : f x = 0 := by
  induction s generalizing x with
  | nil =>
    have h : smul 0 x = x := by funext i; simp [smul, hx i (by simp)]; grind
    have e := hf.scale 0 x
    rw [h] at e
    grind
  | cons i s ih =>
    let y : D E R := fun j => if j = i then 0 else x j
    have hy : f y = 0 := by
      apply ih
      intro j hj
      by_cases h : j = i
      · simp [y,h]
      · simp [y,h,hx j (by simp [hj,h])]
    have e : x = plus (smul (x i) (unit i)) y := by
      funext j
      by_cases h : j = i <;> simp [plus,smul,unit,y,h] <;> grind
    exact (congrArg f e).trans (by rw [hf.add, hf.scale, hu, hy]; grind)

def Probes (q : Tensor E R) : Prop :=
  (∀ i, q (unit i) (unit i) = 0) ∧
  (∀ i j, q (plus (unit i) (unit j)) (plus (unit i) (unit j)) = 0)

theorem polarization (s : List E) (cover : ∀ i, i ∈ s)
    {q : Tensor E R} (h : Bilinear q) : Probes q ↔ ∀ x, q x x = 0 := by
  refine ⟨fun hp x => ?_, fun hx => ⟨fun _ => hx _, fun _ _ => hx _⟩⟩
  have sym : ∀ y z, q y z + q z y = 0 := by
    intro y z
    apply extendZero s (f := fun t => q t z + q z t) _ _ y (by grind)
    · constructor
      · intro a b
        have l := (h.left z).add a b
        have r := (h.right z).add a b
        grind
      · intro a b
        have l := (h.left z).scale a b
        have r := (h.right z).scale a b
        grind
    · intro i
      apply extendZero s (f := fun t => q (unit i) t + q t (unit i)) _ _ z (by grind)
      · constructor
        · intro a b
          have l := (h.left (unit i)).add a b
          have r := (h.right (unit i)).add a b
          grind
        · intro a b
          have l := (h.left (unit i)).scale a b
          have r := (h.right (unit i)).scale a b
          grind
      · intro j
        have a := hp.2 i j
        have b := (h.left (plus (unit i) (unit j))).add (unit i) (unit j)
        have c := (h.right (unit i)).add (unit i) (unit j)
        have d := (h.right (unit j)).add (unit i) (unit j)
        have e := hp.1 i
        have f := hp.1 j
        grind
  have := sym x x
  grind

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] [DecidableEq E] in
theorem tensor_linear {u v : Form E R} (a : Linear u) (b : Linear v) :
    Bilinear (fun x y => u x * v y) := by
  constructor
  · intro y
    constructor
    · intro x z; rw [a.add]; grind
    · intro r x; rw [a.scale]; grind
  · intro x
    constructor
    · intro y z; rw [b.add]; grind
    · intro r y; rw [b.scale]; grind

/-- 'strict' forms are positive above the trial level; 'weak' forms need only
be nonnegative. Typical strict forms are the objective and mass deficits.
One may take arbitrary homogeneous coordinates, including a constant slot. -/
structure Data (V E R : Type) [CommRing R] [LE R] [LT R] [LawfulOrderLT R]
    [IsLinearOrder R] [OrderedRing R] where
  edge : V → V → E
  strict : Form E R → Prop
  weak : Form E R → Prop
  strictLinear : ∀ f, strict f → Linear f
  weakLinear : ∀ f, weak f → Linear f
  useBN : Prop

variable (p : Data V E R)
def pt (a b c d : V) : Tensor E R := fun x y =>
  x (p.edge a c) * y (p.edge b d) + x (p.edge a d) * y (p.edge b c)
  - x (p.edge a b) * y (p.edge c d)
def bn (a b c d : V) : Tensor E R := fun x y =>
  let z := fun i j => x (p.edge i j) * y (p.edge i j)
  z a c + z a d + z b c + z b d - z a b - z c d

/-- Finite conic combinations by construction. -/
inductive Cone : Tensor E R → Prop
  | prod {u v} : (p.strict u ∨ p.weak u) → (p.strict v ∨ p.weak v) →
      Cone (fun x y => u x * v y)
  | square {u} : Linear u → Cone (fun x y => u x * u y)
  | ptolemy (a b c d) : Cone (pt p a b c d)
  | quad (a b c d) : p.useBN → Cone (bn p a b c d)
  | add {f g} : Cone f → Cone g → Cone (fun x y => f x y + g x y)
  | scale {f} (r : R) : 0 ≤ r → Cone f → Cone (fun x y => r * f x y)

structure Valid (x : D E R) : Prop where
  weak : ∀ f, p.weak f → 0 ≤ f x
  ptolemy : ∀ a b c d, 0 ≤ pt p a b c d x x
  quad : p.useBN → ∀ a b c d, 0 ≤ bn p a b c d x x

omit [DecidableEq E] in
theorem cone_nonneg {q : Tensor E R} (hq : Cone p q) {x : D E R} (h : Valid p x)
    (hs : ∀ f, p.strict f → 0 < f x) : 0 ≤ q x x := by
  have nn : ∀ f, p.strict f ∨ p.weak f → 0 ≤ f x := by
    intro f hf
    cases hf with
    | inl a => have := hs f a; grind
    | inr a => exact h.weak f a
  induction hq with
  | prod a b => exact OrderedRing.mul_nonneg (nn _ a) (nn _ b)
  | @square u a =>
    by_cases k : 0 ≤ u x
    · exact OrderedRing.mul_nonneg k k
    · have hneg : 0 ≤ -u x := by grind
      have := OrderedRing.mul_nonneg hneg hneg
      grind
  | ptolemy a b c d => exact h.ptolemy a b c d
  | quad a b c d k => exact h.quad k a b c d
  | add _ _ i j => grind
  | scale r hr _ i => exact OrderedRing.mul_nonneg hr i

omit [DecidableEq E] in
theorem cone_linear {q : Tensor E R} (hq : Cone p q) : Bilinear q := by
  have lin : ∀ f, p.strict f ∨ p.weak f → Linear f :=
    fun f a => a.elim (p.strictLinear f) (p.weakLinear f)
  induction hq with
  | prod a b => exact tensor_linear (lin _ a) (lin _ b)
  | square a => exact tensor_linear a a
  | ptolemy a b c d =>
    constructor <;> intro z <;> constructor <;> intro r t <;> simp only [pt,plus,smul] <;> grind
  | quad a b c d k =>
    constructor <;> intro z <;> constructor <;> intro r t <;> simp only [bn,plus,smul] <;> grind
  | add _ _ i j =>
    constructor
    · intro z; constructor
      · intro a b; have := (i.left z).add a b; have := (j.left z).add a b; grind
      · intro a b; have := (i.left z).scale a b; have := (j.left z).scale a b; grind
    · intro z; constructor
      · intro a b; have := (i.right z).add a b; have := (j.right z).add a b; grind
      · intro a b; have := (i.right z).scale a b; have := (j.right z).scale a b; grind
  | scale r _ _ i =>
    constructor
    · intro z; constructor
      · intro a b; have := (i.left z).add a b; grind
      · intro a b; have := (i.left z).scale a b; grind
    · intro z; constructor
      · intro a b; have := (i.right z).add a b; grind
      · intro a b; have := (i.right z).scale a b; grind

/-- A cancellation with one distinguished strictly positive product
excludes a simultaneous violation. The probes do not have to be metrics. -/
theorem quadratic_routing_collapse (s : List E) (cover : ∀ i, i ∈ s)
    {q : Tensor E R} (hq : Cone p q) {u v : Form E R}
    (hu : p.strict u) (hv : p.strict v) {r : R} (hr : 0 < r)
    (check : Probes (fun x y => q x y + r * (u x * v y)))
    {x : D E R} (h : Valid p x) : ∃ f, p.strict f ∧ f x ≤ 0 := by
  have hpr : Cone p (fun x y => u x * v y) := .prod (.inl hu) (.inl hv)
  have hb := cone_linear p (.add hq (.scale r (by grind) hpr))
  have hz := (polarization s cover hb).mp check x
  by_cases hex : ∃ f, p.strict f ∧ f x ≤ 0
  · exact hex
  have hs : ∀ f, p.strict f → 0 < f x := by grind
  have hq0 := cone_nonneg p hq h hs
  have hp := OrderedRing.mul_pos hr (OrderedRing.mul_pos (hs u hu) (hs v hv))
  grind

/-- In applications m is four times the unordered weighted distance sum,
and k the squared total mass. Denominators can be cleared into m and k.
Strict rows can include the objective itself as well as any positive
multiple of a mass deficit, by absorbing the multiplier into k and m. -/
theorem zhou_collapse (s : List E) (cover : ∀ i, i ∈ s)
    {q : Tensor E R} (hq : Cone p q) {u v : Form E R}
    (hu : p.strict u) (hv : p.strict v) {r : R} (hr : 0 < r)
    (check : Probes (fun x y => q x y + r * (u x * v y)))
    {x : D E R} (h : Valid p x) (S : Form E R) (B : R) (hb : 0 ≤ B)
    (mass : ∀ f, p.strict f → f = S ∨
      ∃ (k : R) (m : Form E R), 0 < k ∧ m x ≤ k ∧ f x = k * S x - B * m x) :
    S x ≤ B := by
  obtain ⟨f,hf,hle⟩ := quadratic_routing_collapse p s cover hq hu hv hr check h
  rcases mass f hf with he | ⟨k,m,hk,hm,eq⟩
  · grind
  by_cases ht : S x ≤ B
  · exact ht
  have ht' : 0 < S x - B := by grind
  have hm' : 0 ≤ k - m x := by grind
  have pos := OrderedRing.mul_pos hk ht'
  have nn := OrderedRing.mul_nonneg hb hm'
  grind

#print axioms polarization
#print axioms quadratic_routing_collapse
#print axioms zhou_collapse
end Quadratic
