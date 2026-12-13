/-
  MathFrontier.IcosahedronCAT0
  ============================
  Unconditional, zero-dependency Lean 4.35.0 proof that on the 12-vertex,
  30-edge icosahedron graph, every pseudometric satisfying Ptolemy's inequality
  (hence every CAT(0) pseudometric) and Zhou's copositive mass constraint
  J - 2d ∈ COP_12 obeys:

      ∑_{e ∈ E(Icosahedron)} d(e) ≤ 2097 / 100 = 20.97 < 21 = U_CP^Δ(Icosahedron),

  strictly separating the CAT(0)-copositive bound from Zhou's triangle-copositive
  metric bound 21 without any automorphism-invariance assumption.

  Companion exact-rational scripts in `experiments/icosahedron/` also verify:
    - `lower.py`: exact enumeration of all 3^11 colorings proving L_3(Icosa) = 81/4.
    - `tangent.py` + `tangent.json`: exact local-rigidity certificate proving
      total(d) - 81/4 ≤ (-1/9 + (1220/9) ε) W, ruling out any CAT(0) improvement
      within ℓ_∞ distance 1/1220 of every optimal 3-block (9,9,9) configuration.

  Zero `sorry`, zero `native_decide`, standard Lean axioms only.
-/

import Std
open Lean.Grind Std
namespace Icosa
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192
variable {R : Type} [CommRing R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
abbrev V := Fin 12
def total (d : V → V → R) : R :=
  d 0 1 + d 0 5 + d 0 7 + d 0 8 + d 0 11 + d 1 2 + d 1 5 + d 1 6 + d 1 8 + d 2 3 + d 2 6 + d 2 8 + d 2 9 + d 3 4 + d 3 6 + d 3 9 + d 3 10 + d 4 5 + d 4 6 + d 4 10 + d 4 11 + d 5 6 + d 5 11 + d 7 8 + d 7 9 + d 7 10 + d 7 11 + d 8 9 + d 9 10 + d 10 11
structure Tests (d : V → V → R) : Prop where
  t0_1_4 : d 0 1 ≤ d 0 4 + d 1 4
  t0_1_9 : d 0 1 ≤ d 0 9 + d 1 9
  t0_5_2 : d 0 5 ≤ d 0 2 + d 2 5
  t0_5_10 : d 0 5 ≤ d 0 10 + d 5 10
  t0_7_2 : d 0 7 ≤ d 0 2 + d 2 7
  t0_7_4 : d 0 7 ≤ d 0 4 + d 4 7
  t0_8_6 : d 0 8 ≤ d 0 6 + d 6 8
  t0_8_10 : d 0 8 ≤ d 0 10 + d 8 10
  t0_11_6 : d 0 11 ≤ d 0 6 + d 6 11
  t0_11_9 : d 0 11 ≤ d 0 9 + d 9 11
  t1_2_4 : d 1 2 ≤ d 1 4 + d 2 4
  t1_2_7 : d 1 2 ≤ d 1 7 + d 2 7
  t1_5_3 : d 1 5 ≤ d 1 3 + d 3 5
  t1_5_7 : d 1 5 ≤ d 1 7 + d 5 7
  t1_6_9 : d 1 6 ≤ d 1 9 + d 6 9
  t1_6_11 : d 1 6 ≤ d 1 11 + d 6 11
  t1_8_3 : d 1 8 ≤ d 1 3 + d 3 8
  t1_8_11 : d 1 8 ≤ d 1 11 + d 8 11
  t2_3_5 : d 2 3 ≤ d 2 5 + d 3 5
  t2_3_7 : d 2 3 ≤ d 2 7 + d 3 7
  t2_6_0 : d 2 6 ≤ d 0 2 + d 0 6
  t2_6_10 : d 2 6 ≤ d 2 10 + d 6 10
  t2_8_5 : d 2 8 ≤ d 2 5 + d 5 8
  t2_8_10 : d 2 8 ≤ d 2 10 + d 8 10
  t2_9_0 : d 2 9 ≤ d 0 2 + d 0 9
  t2_9_4 : d 2 9 ≤ d 2 4 + d 4 9
  t3_4_1 : d 3 4 ≤ d 1 3 + d 1 4
  t3_4_7 : d 3 4 ≤ d 3 7 + d 4 7
  t3_6_8 : d 3 6 ≤ d 3 8 + d 6 8
  t3_6_11 : d 3 6 ≤ d 3 11 + d 6 11
  t3_9_1 : d 3 9 ≤ d 1 3 + d 1 9
  t3_9_11 : d 3 9 ≤ d 3 11 + d 9 11
  t3_10_5 : d 3 10 ≤ d 3 5 + d 5 10
  t3_10_8 : d 3 10 ≤ d 3 8 + d 8 10
  t4_5_2 : d 4 5 ≤ d 2 4 + d 2 5
  t4_5_7 : d 4 5 ≤ d 4 7 + d 5 7
  t4_6_0 : d 4 6 ≤ d 0 4 + d 0 6
  t4_6_9 : d 4 6 ≤ d 4 9 + d 6 9
  t4_10_0 : d 4 10 ≤ d 0 4 + d 0 10
  t4_10_2 : d 4 10 ≤ d 2 4 + d 2 10
  t4_11_1 : d 4 11 ≤ d 1 4 + d 1 11
  t4_11_9 : d 4 11 ≤ d 4 9 + d 9 11
  t5_6_8 : d 5 6 ≤ d 5 8 + d 6 8
  t5_6_10 : d 5 6 ≤ d 5 10 + d 6 10
  t5_11_3 : d 5 11 ≤ d 3 5 + d 3 11
  t5_11_8 : d 5 11 ≤ d 5 8 + d 8 11
  t7_8_3 : d 7 8 ≤ d 3 7 + d 3 8
  t7_8_5 : d 7 8 ≤ d 5 7 + d 5 8
  t7_9_1 : d 7 9 ≤ d 1 7 + d 1 9
  t7_9_4 : d 7 9 ≤ d 4 7 + d 4 9
  t7_10_2 : d 7 10 ≤ d 2 7 + d 2 10
  t7_10_5 : d 7 10 ≤ d 5 7 + d 5 10
  t7_11_1 : d 7 11 ≤ d 1 7 + d 1 11
  t7_11_3 : d 7 11 ≤ d 3 7 + d 3 11
  t8_9_6 : d 8 9 ≤ d 6 8 + d 6 9
  t8_9_11 : d 8 9 ≤ d 8 11 + d 9 11
  t9_10_0 : d 9 10 ≤ d 0 9 + d 0 10
  t9_10_6 : d 9 10 ≤ d 6 9 + d 6 10
  t10_11_6 : d 10 11 ≤ d 6 10 + d 6 11
  t10_11_8 : d 10 11 ≤ d 8 10 + d 8 11
  w0 : 4 * (2 * (d 0 1 + d 0 5 + d 0 7 + d 0 8 + d 0 11) + d 1 5 + d 1 7 + d 1 8 + d 1 11 + d 5 7 + d 5 8 + d 5 11 + d 7 8 + d 7 11 + d 8 11) ≤ 49
  w1 : 4 * (2 * (d 0 1 + d 1 2 + d 1 5 + d 1 6 + d 1 8) + d 0 2 + d 0 5 + d 0 6 + d 0 8 + d 2 5 + d 2 6 + d 2 8 + d 5 6 + d 5 8 + d 6 8) ≤ 49
  w2 : 4 * (2 * (d 1 2 + d 2 3 + d 2 6 + d 2 8 + d 2 9) + d 1 3 + d 1 6 + d 1 8 + d 1 9 + d 3 6 + d 3 8 + d 3 9 + d 6 8 + d 6 9 + d 8 9) ≤ 49
  w3 : 4 * (2 * (d 2 3 + d 3 4 + d 3 6 + d 3 9 + d 3 10) + d 2 4 + d 2 6 + d 2 9 + d 2 10 + d 4 6 + d 4 9 + d 4 10 + d 6 9 + d 6 10 + d 9 10) ≤ 49
  w4 : 4 * (2 * (d 3 4 + d 4 5 + d 4 6 + d 4 10 + d 4 11) + d 3 5 + d 3 6 + d 3 10 + d 3 11 + d 5 6 + d 5 10 + d 5 11 + d 6 10 + d 6 11 + d 10 11) ≤ 49
  w5 : 4 * (2 * (d 0 5 + d 1 5 + d 4 5 + d 5 6 + d 5 11) + d 0 1 + d 0 4 + d 0 6 + d 0 11 + d 1 4 + d 1 6 + d 1 11 + d 4 6 + d 4 11 + d 6 11) ≤ 49
  w6 : 4 * (2 * (d 1 6 + d 2 6 + d 3 6 + d 4 6 + d 5 6) + d 1 2 + d 1 3 + d 1 4 + d 1 5 + d 2 3 + d 2 4 + d 2 5 + d 3 4 + d 3 5 + d 4 5) ≤ 49
  w7 : 4 * (2 * (d 0 7 + d 7 8 + d 7 9 + d 7 10 + d 7 11) + d 0 8 + d 0 9 + d 0 10 + d 0 11 + d 8 9 + d 8 10 + d 8 11 + d 9 10 + d 9 11 + d 10 11) ≤ 49
  w8 : 4 * (2 * (d 0 8 + d 1 8 + d 2 8 + d 7 8 + d 8 9) + d 0 1 + d 0 2 + d 0 7 + d 0 9 + d 1 2 + d 1 7 + d 1 9 + d 2 7 + d 2 9 + d 7 9) ≤ 49
  w9 : 4 * (2 * (d 2 9 + d 3 9 + d 7 9 + d 8 9 + d 9 10) + d 2 3 + d 2 7 + d 2 8 + d 2 10 + d 3 7 + d 3 8 + d 3 10 + d 7 8 + d 7 10 + d 8 10) ≤ 49
  w10 : 4 * (2 * (d 3 10 + d 4 10 + d 7 10 + d 9 10 + d 10 11) + d 3 4 + d 3 7 + d 3 9 + d 3 11 + d 4 7 + d 4 9 + d 4 11 + d 7 9 + d 7 11 + d 9 11) ≤ 49
  w11 : 4 * (2 * (d 0 11 + d 4 11 + d 5 11 + d 7 11 + d 10 11) + d 0 4 + d 0 5 + d 0 7 + d 0 10 + d 4 5 + d 4 7 + d 4 10 + d 5 7 + d 5 10 + d 7 10) ≤ 49

private theorem joinI {a b c e : R} (h : a ≤ b) (k : c ≤ e) : a+c ≤ b+e := by grind
private theorem scaleI (n : R) (p : 0 ≤ n) {a b : R} (h : a ≤ b) : n*a ≤ n*b :=
  OrderedRing.mul_le_mul_of_nonneg_left h p
variable {d : V → V → R}

private theorem b0_1 (h : Tests d) (hS : 2097 < 100 * total d) : 554 ≤ 1000 * d 0 1 := by
  have aux := (joinI (joinI (joinI (joinI (joinI (scaleI (152 : R) (by grind) (h.t0_5_2))
      (joinI (scaleI (200 : R) (by grind) (h.t0_5_10))
      (scaleI (40 : R) (by grind) (h.t0_7_2))))
      (joinI (joinI (scaleI (312 : R) (by grind) (h.t0_7_4))
      (scaleI (288 : R) (by grind) (h.t0_8_6)))
      (joinI (scaleI (176 : R) (by grind) (h.t0_8_10))
      (scaleI (152 : R) (by grind) (h.t0_11_6)))))
      (joinI (joinI (scaleI (112 : R) (by grind) (h.t0_11_9))
      (joinI (scaleI (224 : R) (by grind) (h.t1_2_4))
      (scaleI (64 : R) (by grind) (h.t1_5_3))))
      (joinI (joinI (scaleI (248 : R) (by grind) (h.t1_5_7))
      (scaleI (24 : R) (by grind) (h.t1_6_9)))
      (joinI (scaleI (112 : R) (by grind) (h.t1_6_11))
      (scaleI (264 : R) (by grind) (h.t1_8_3))))))
      (joinI (joinI (joinI (scaleI (160 : R) (by grind) (h.t1_8_11))
      (joinI (scaleI (112 : R) (by grind) (h.t2_3_7))
      (scaleI (184 : R) (by grind) (h.t2_8_5))))
      (joinI (joinI (scaleI (304 : R) (by grind) (h.t2_8_10))
      (scaleI (264 : R) (by grind) (h.t2_9_0)))
      (joinI (scaleI (136 : R) (by grind) (h.t2_9_4))
      (scaleI (112 : R) (by grind) (h.t3_4_1)))))
      (joinI (joinI (scaleI (24 : R) (by grind) (h.t3_6_11))
      (joinI (scaleI (224 : R) (by grind) (h.t3_9_1))
      (scaleI (176 : R) (by grind) (h.t3_10_5))))
      (joinI (joinI (scaleI (320 : R) (by grind) (h.t4_5_2))
      (scaleI (56 : R) (by grind) (h.t4_5_7)))
      (joinI (scaleI (40 : R) (by grind) (h.t4_6_0))
      (scaleI (160 : R) (by grind) (h.t4_6_9)))))))
      (joinI (joinI (joinI (joinI (scaleI (152 : R) (by grind) (h.t4_10_0))
      (joinI (scaleI (216 : R) (by grind) (h.t4_11_1))
      (scaleI (72 : R) (by grind) (h.t4_11_9))))
      (joinI (joinI (scaleI (96 : R) (by grind) (h.t5_6_8))
      (scaleI (192 : R) (by grind) (h.t5_6_10)))
      (joinI (scaleI (376 : R) (by grind) (h.t5_11_3))
      (scaleI (264 : R) (by grind) (h.t7_8_3)))))
      (joinI (joinI (scaleI (312 : R) (by grind) (h.t7_8_5))
      (joinI (scaleI (216 : R) (by grind) (h.t7_9_1))
      (scaleI (272 : R) (by grind) (h.t7_9_4))))
      (joinI (joinI (scaleI (240 : R) (by grind) (h.t7_10_2))
      (scaleI (176 : R) (by grind) (h.t7_11_3)))
      (joinI (scaleI (208 : R) (by grind) (h.t8_9_6))
      (scaleI (392 : R) (by grind) (h.t8_9_11))))))
      (joinI (joinI (joinI (scaleI (40 : R) (by grind) (h.t9_10_0))
      (joinI (scaleI (224 : R) (by grind) (h.t9_10_6))
      (scaleI (152 : R) (by grind) (h.t10_11_6))))
      (joinI (joinI (scaleI (75 : R) (by grind) (h.w0))
      (scaleI (73 : R) (by grind) (h.w1)))
      (joinI (scaleI (75 : R) (by grind) (h.w2))
      (scaleI (79 : R) (by grind) (h.w3)))))
      (joinI (joinI (joinI (scaleI (63 : R) (by grind) (h.w4))
      (scaleI (47 : R) (by grind) (h.w5)))
      (joinI (scaleI (91 : R) (by grind) (h.w6))
      (scaleI (63 : R) (by grind) (h.w7))))
      (joinI (joinI (scaleI (41 : R) (by grind) (h.w8))
      (scaleI (57 : R) (by grind) (h.w9)))
      (joinI (scaleI (81 : R) (by grind) (h.w10))
      (scaleI (79 : R) (by grind) (h.w11))))))))
  unfold total at hS
  grind only

private theorem b4_6 (h : Tests d) (hS : 2097 < 100 * total d) : 554 ≤ 1000 * d 4 6 := by
  have aux := (joinI (joinI (joinI (joinI (joinI (scaleI (40 : R) (by grind) (h.t0_1_4))
      (joinI (scaleI (248 : R) (by grind) (h.t0_1_9))
      (scaleI (320 : R) (by grind) (h.t0_5_2))))
      (joinI (joinI (scaleI (56 : R) (by grind) (h.t0_5_10))
      (scaleI (152 : R) (by grind) (h.t0_7_4)))
      (joinI (scaleI (112 : R) (by grind) (h.t0_8_6))
      (scaleI (216 : R) (by grind) (h.t0_11_6)))))
      (joinI (joinI (scaleI (160 : R) (by grind) (h.t0_11_9))
      (joinI (scaleI (184 : R) (by grind) (h.t1_5_3))
      (scaleI (192 : R) (by grind) (h.t1_5_7))))
      (joinI (joinI (scaleI (112 : R) (by grind) (h.t1_6_9))
      (scaleI (112 : R) (by grind) (h.t1_6_11)))
      (joinI (scaleI (112 : R) (by grind) (h.t1_8_11))
      (scaleI (96 : R) (by grind) (h.t2_3_5))))))
      (joinI (joinI (joinI (scaleI (304 : R) (by grind) (h.t2_3_7))
      (joinI (scaleI (136 : R) (by grind) (h.t2_6_0))
      (scaleI (24 : R) (by grind) (h.t2_8_10))))
      (joinI (joinI (scaleI (48 : R) (by grind) (h.t2_9_0))
      (scaleI (264 : R) (by grind) (h.t2_9_4)))
      (joinI (scaleI (376 : R) (by grind) (h.t3_4_1))
      (scaleI (88 : R) (by grind) (h.t3_4_7)))))
      (joinI (joinI (joinI (scaleI (176 : R) (by grind) (h.t3_6_8))
      (scaleI (248 : R) (by grind) (h.t3_6_11)))
      (joinI (scaleI (208 : R) (by grind) (h.t3_9_1))
      (scaleI (392 : R) (by grind) (h.t3_9_11))))
      (joinI (joinI (scaleI (224 : R) (by grind) (h.t3_10_5))
      (scaleI (264 : R) (by grind) (h.t3_10_8)))
      (joinI (scaleI (64 : R) (by grind) (h.t4_5_2))
      (scaleI (288 : R) (by grind) (h.t4_5_7)))))))
      (joinI (joinI (joinI (joinI (scaleI (224 : R) (by grind) (h.t4_10_0))
      (joinI (scaleI (40 : R) (by grind) (h.t4_10_2))
      (scaleI (152 : R) (by grind) (h.t4_11_1))))
      (joinI (joinI (scaleI (200 : R) (by grind) (h.t4_11_9))
      (scaleI (152 : R) (by grind) (h.t5_6_8)))
      (joinI (scaleI (160 : R) (by grind) (h.t5_6_10))
      (scaleI (88 : R) (by grind) (h.t5_11_3)))))
      (joinI (joinI (scaleI (376 : R) (by grind) (h.t5_11_8))
      (joinI (scaleI (176 : R) (by grind) (h.t7_8_3))
      (scaleI (224 : R) (by grind) (h.t7_9_1))))
      (joinI (joinI (scaleI (40 : R) (by grind) (h.t7_9_4))
      (scaleI (152 : R) (by grind) (h.t7_10_2)))
      (joinI (scaleI (240 : R) (by grind) (h.t7_11_1))
      (scaleI (224 : R) (by grind) (h.t8_9_6))))))
      (joinI (joinI (joinI (scaleI (184 : R) (by grind) (h.t9_10_0))
      (joinI (scaleI (216 : R) (by grind) (h.t9_10_6))
      (scaleI (176 : R) (by grind) (h.t10_11_8))))
      (joinI (joinI (scaleI (85 : R) (by grind) (h.w0))
      (scaleI (47 : R) (by grind) (h.w1)))
      (joinI (scaleI (119 : R) (by grind) (h.w2))
      (scaleI (19 : R) (by grind) (h.w3)))))
      (joinI (joinI (joinI (scaleI (75 : R) (by grind) (h.w4))
      (scaleI (69 : R) (by grind) (h.w5)))
      (joinI (scaleI (73 : R) (by grind) (h.w6))
      (scaleI (81 : R) (by grind) (h.w7))))
      (joinI (joinI (scaleI (79 : R) (by grind) (h.w8))
      (scaleI (35 : R) (by grind) (h.w9)))
      (joinI (scaleI (107 : R) (by grind) (h.w10))
      (scaleI (35 : R) (by grind) (h.w11))))))))
  unfold total at hS
  grind only

private theorem b1_6 (h : Tests d) (hS : 2097 < 100 * total d) : 554 ≤ 1000 * d 1 6 := by
  have aux := (joinI (joinI (joinI (joinI (joinI (scaleI (144 : R) (by grind) (h.t0_1_4))
      (joinI (scaleI (232 : R) (by grind) (h.t0_1_9))
      (scaleI (336 : R) (by grind) (h.t0_5_2))))
      (joinI (joinI (scaleI (160 : R) (by grind) (h.t0_5_10))
      (scaleI (264 : R) (by grind) (h.t0_7_4)))
      (joinI (scaleI (176 : R) (by grind) (h.t0_8_10))
      (scaleI (216 : R) (by grind) (h.t0_11_6)))))
      (joinI (joinI (scaleI (192 : R) (by grind) (h.t0_11_9))
      (joinI (scaleI (280 : R) (by grind) (h.t1_2_4))
      (scaleI (176 : R) (by grind) (h.t1_2_7))))
      (joinI (joinI (scaleI (368 : R) (by grind) (h.t1_5_3))
      (scaleI (96 : R) (by grind) (h.t1_5_7)))
      (joinI (scaleI (152 : R) (by grind) (h.t1_8_3))
      (scaleI (192 : R) (by grind) (h.t1_8_11))))))
      (joinI (joinI (joinI (scaleI (72 : R) (by grind) (h.t2_3_5))
      (joinI (scaleI (296 : R) (by grind) (h.t2_3_7))
      (scaleI (168 : R) (by grind) (h.t2_6_0))))
      (joinI (joinI (scaleI (144 : R) (by grind) (h.t2_6_10))
      (scaleI (184 : R) (by grind) (h.t2_8_5)))
      (joinI (scaleI (272 : R) (by grind) (h.t2_8_10))
      (scaleI (56 : R) (by grind) (h.t2_9_0)))))
      (joinI (joinI (joinI (scaleI (424 : R) (by grind) (h.t2_9_4))
      (scaleI (8 : R) (by grind) (h.t3_6_8)))
      (joinI (scaleI (104 : R) (by grind) (h.t3_6_11))
      (scaleI (40 : R) (by grind) (h.t3_9_1))))
      (joinI (joinI (scaleI (240 : R) (by grind) (h.t3_9_11))
      (scaleI (408 : R) (by grind) (h.t4_5_7)))
      (joinI (scaleI (144 : R) (by grind) (h.t4_6_9))
      (scaleI (32 : R) (by grind) (h.t4_10_0)))))))
      (joinI (joinI (joinI (joinI (scaleI (160 : R) (by grind) (h.t4_11_1))
      (joinI (scaleI (160 : R) (by grind) (h.t4_11_9))
      (scaleI (32 : R) (by grind) (h.t5_6_8))))
      (joinI (joinI (scaleI (288 : R) (by grind) (h.t5_6_10))
      (scaleI (208 : R) (by grind) (h.t5_11_3)))
      (joinI (scaleI (288 : R) (by grind) (h.t5_11_8))
      (scaleI (232 : R) (by grind) (h.t7_8_3)))))
      (joinI (joinI (scaleI (256 : R) (by grind) (h.t7_9_1))
      (joinI (scaleI (120 : R) (by grind) (h.t7_10_2))
      (scaleI (56 : R) (by grind) (h.t7_10_5))))
      (joinI (joinI (scaleI (144 : R) (by grind) (h.t7_11_1))
      (scaleI (120 : R) (by grind) (h.t7_11_3)))
      (joinI (scaleI (320 : R) (by grind) (h.t8_9_6))
      (scaleI (48 : R) (by grind) (h.t8_9_11))))))
      (joinI (joinI (joinI (scaleI (104 : R) (by grind) (h.t9_10_0))
      (joinI (scaleI (8 : R) (by grind) (h.t9_10_6))
      (scaleI (120 : R) (by grind) (h.t10_11_6))))
      (joinI (joinI (scaleI (77 : R) (by grind) (h.w0))
      (scaleI (49 : R) (by grind) (h.w1)))
      (joinI (scaleI (41 : R) (by grind) (h.w2))
      (scaleI (77 : R) (by grind) (h.w3)))))
      (joinI (joinI (joinI (scaleI (63 : R) (by grind) (h.w4))
      (scaleI (47 : R) (by grind) (h.w5)))
      (joinI (scaleI (99 : R) (by grind) (h.w6))
      (scaleI (55 : R) (by grind) (h.w7))))
      (joinI (joinI (scaleI (91 : R) (by grind) (h.w8))
      (scaleI (57 : R) (by grind) (h.w9)))
      (joinI (scaleI (105 : R) (by grind) (h.w10))
      (scaleI (63 : R) (by grind) (h.w11))))))))
  unfold total at hS
  grind only

private theorem b0_4 (h : Tests d) (hS : 2097 < 100 * total d) : 1000 * d 0 4 ≤ 472 := by
  have aux := (joinI (joinI (joinI (joinI (joinI (scaleI (112 : R) (by grind) (h.t0_1_4))
      (joinI (scaleI (248 : R) (by grind) (h.t0_1_9))
      (scaleI (104 : R) (by grind) (h.t0_5_2))))
      (joinI (joinI (scaleI (124 : R) (by grind) (h.t0_5_10))
      (scaleI (128 : R) (by grind) (h.t0_7_2)))
      (joinI (scaleI (156 : R) (by grind) (h.t0_7_4))
      (scaleI (16 : R) (by grind) (h.t0_8_6)))))
      (joinI (joinI (scaleI (188 : R) (by grind) (h.t0_8_10))
      (joinI (scaleI (16 : R) (by grind) (h.t0_11_6))
      (scaleI (180 : R) (by grind) (h.t0_11_9))))
      (joinI (joinI (scaleI (212 : R) (by grind) (h.t1_2_4))
      (scaleI (156 : R) (by grind) (h.t1_2_7)))
      (joinI (scaleI (112 : R) (by grind) (h.t1_5_3))
      (scaleI (232 : R) (by grind) (h.t1_5_7))))))
      (joinI (joinI (joinI (scaleI (296 : R) (by grind) (h.t1_6_9))
      (joinI (scaleI (164 : R) (by grind) (h.t1_6_11))
      (scaleI (140 : R) (by grind) (h.t1_8_11))))
      (joinI (joinI (scaleI (32 : R) (by grind) (h.t2_3_5))
      (scaleI (352 : R) (by grind) (h.t2_6_0)))
      (joinI (scaleI (32 : R) (by grind) (h.t2_8_5))
      (scaleI (8 : R) (by grind) (h.t2_9_0)))))
      (joinI (joinI (scaleI (40 : R) (by grind) (h.t2_9_4))
      (joinI (scaleI (156 : R) (by grind) (h.t3_4_1))
      (scaleI (48 : R) (by grind) (h.t3_4_7))))
      (joinI (joinI (scaleI (124 : R) (by grind) (h.t3_6_8))
      (scaleI (48 : R) (by grind) (h.t3_10_8)))
      (joinI (scaleI (88 : R) (by grind) (h.t4_5_2))
      (scaleI (140 : R) (by grind) (h.t4_5_7)))))))
      (joinI (joinI (joinI (joinI (scaleI (96 : R) (by grind) (h.t4_6_0))
      (joinI (scaleI (248 : R) (by grind) (h.t4_6_9))
      (scaleI (268 : R) (by grind) (h.t4_10_2))))
      (joinI (joinI (scaleI (32 : R) (by grind) (h.t4_11_1))
      (scaleI (164 : R) (by grind) (h.t4_11_9)))
      (joinI (scaleI (96 : R) (by grind) (h.t5_6_8))
      (scaleI (232 : R) (by grind) (h.t5_6_10)))))
      (joinI (joinI (scaleI (64 : R) (by grind) (h.t7_8_3))
      (joinI (scaleI (60 : R) (by grind) (h.t7_9_1))
      (scaleI (200 : R) (by grind) (h.t7_9_4))))
      (joinI (joinI (scaleI (308 : R) (by grind) (h.t7_10_2))
      (scaleI (48 : R) (by grind) (h.t7_11_1)))
      (joinI (scaleI (188 : R) (by grind) (h.t7_11_3))
      (scaleI (200 : R) (by grind) (h.t9_10_0))))))
      (joinI (joinI (joinI (scaleI (44 : R) (by grind) (h.t9_10_6))
      (joinI (scaleI (188 : R) (by grind) (h.t10_11_6))
      (scaleI (32 : R) (by grind) (h.t10_11_8))))
      (joinI (joinI (scaleI (4 : R) (by grind) (h.w0))
      (scaleI (28 : R) (by grind) (h.w1)))
      (joinI (scaleI (31 : R) (by grind) (h.w2))
      (scaleI (116 : R) (by grind) (h.w3)))))
      (joinI (joinI (scaleI (92 : R) (by grind) (h.w5))
      (joinI (scaleI (36 : R) (by grind) (h.w6))
      (scaleI (39 : R) (by grind) (h.w7))))
      (joinI (joinI (scaleI (120 : R) (by grind) (h.w8))
      (scaleI (28 : R) (by grind) (h.w9)))
      (joinI (scaleI (47 : R) (by grind) (h.w10))
      (scaleI (89 : R) (by grind) (h.w11))))))))
  unfold total at hS
  grind only

private theorem b0_6 (h : Tests d) (hS : 2097 < 100 * total d) : 1000 * d 0 6 ≤ 472 := by
  have aux := (joinI (joinI (joinI (joinI (joinI (scaleI (16 : R) (by grind) (h.t0_1_4))
      (joinI (scaleI (60 : R) (by grind) (h.t0_1_9))
      (scaleI (28 : R) (by grind) (h.t0_5_2))))
      (joinI (joinI (scaleI (32 : R) (by grind) (h.t0_5_10))
      (scaleI (8 : R) (by grind) (h.t0_7_2)))
      (joinI (scaleI (60 : R) (by grind) (h.t0_7_4))
      (scaleI (24 : R) (by grind) (h.t0_8_6)))))
      (joinI (joinI (scaleI (68 : R) (by grind) (h.t0_8_10))
      (joinI (scaleI (24 : R) (by grind) (h.t0_11_6))
      (scaleI (96 : R) (by grind) (h.t0_11_9))))
      (joinI (joinI (scaleI (32 : R) (by grind) (h.t1_2_4))
      (scaleI (52 : R) (by grind) (h.t1_2_7)))
      (joinI (scaleI (52 : R) (by grind) (h.t1_6_9))
      (scaleI (24 : R) (by grind) (h.t1_6_11))))))
      (joinI (joinI (joinI (scaleI (24 : R) (by grind) (h.t1_8_3))
      (joinI (scaleI (68 : R) (by grind) (h.t1_8_11))
      (scaleI (16 : R) (by grind) (h.t2_3_7))))
      (joinI (joinI (scaleI (52 : R) (by grind) (h.t2_6_0))
      (scaleI (32 : R) (by grind) (h.t2_6_10)))
      (joinI (scaleI (100 : R) (by grind) (h.t2_8_10))
      (scaleI (64 : R) (by grind) (h.t2_9_0)))))
      (joinI (joinI (joinI (scaleI (28 : R) (by grind) (h.t2_9_4))
      (scaleI (44 : R) (by grind) (h.t3_4_1)))
      (joinI (scaleI (44 : R) (by grind) (h.t3_6_8))
      (scaleI (24 : R) (by grind) (h.t3_6_11))))
      (joinI (joinI (scaleI (16 : R) (by grind) (h.t3_9_1))
      (scaleI (64 : R) (by grind) (h.t4_5_2)))
      (joinI (scaleI (32 : R) (by grind) (h.t4_5_7))
      (scaleI (16 : R) (by grind) (h.t4_6_0)))))))
      (joinI (joinI (joinI (joinI (scaleI (96 : R) (by grind) (h.t4_6_9))
      (joinI (scaleI (76 : R) (by grind) (h.t4_10_0))
      (scaleI (28 : R) (by grind) (h.t4_10_2))))
      (joinI (joinI (scaleI (60 : R) (by grind) (h.t4_11_1))
      (scaleI (96 : R) (by grind) (h.t4_11_9)))
      (joinI (scaleI (36 : R) (by grind) (h.t5_6_8))
      (scaleI (24 : R) (by grind) (h.t5_6_10)))))
      (joinI (joinI (scaleI (40 : R) (by grind) (h.t5_11_3))
      (joinI (scaleI (64 : R) (by grind) (h.t5_11_8))
      (scaleI (24 : R) (by grind) (h.t7_8_3))))
      (joinI (joinI (scaleI (16 : R) (by grind) (h.t7_9_1))
      (scaleI (8 : R) (by grind) (h.t7_11_1)))
      (joinI (scaleI (44 : R) (by grind) (h.t7_11_3))
      (scaleI (64 : R) (by grind) (h.t8_9_6))))))
      (joinI (joinI (joinI (scaleI (36 : R) (by grind) (h.t8_9_11))
      (joinI (scaleI (16 : R) (by grind) (h.t9_10_6))
      (scaleI (112 : R) (by grind) (h.t10_11_6))))
      (joinI (joinI (scaleI (3 : R) (by grind) (h.w0))
      (scaleI (22 : R) (by grind) (h.w1)))
      (joinI (scaleI (20 : R) (by grind) (h.w2))
      (scaleI (37 : R) (by grind) (h.w3)))))
      (joinI (joinI (joinI (scaleI (9 : R) (by grind) (h.w4))
      (scaleI (37 : R) (by grind) (h.w5)))
      (joinI (scaleI (1 : R) (by grind) (h.w6))
      (scaleI (39 : R) (by grind) (h.w7))))
      (joinI (joinI (scaleI (16 : R) (by grind) (h.w8))
      (scaleI (3 : R) (by grind) (h.w9)))
      (joinI (scaleI (18 : R) (by grind) (h.w10))
      (scaleI (5 : R) (by grind) (h.w11))))))))
  unfold total at hS
  grind only

private theorem b1_4 (h : Tests d) (hS : 2097 < 100 * total d) : 248 ≤ 1000 * d 1 4 := by
  have aux := (joinI (joinI (joinI (joinI (joinI (scaleI (32 : R) (by grind) (h.t0_1_4))
      (joinI (scaleI (16 : R) (by grind) (h.t0_1_9))
      (scaleI (16 : R) (by grind) (h.t0_5_2))))
      (joinI (scaleI (16 : R) (by grind) (h.t0_5_10))
      (joinI (scaleI (24 : R) (by grind) (h.t0_7_2))
      (scaleI (16 : R) (by grind) (h.t0_8_6)))))
      (joinI (joinI (scaleI (32 : R) (by grind) (h.t0_8_10))
      (joinI (scaleI (40 : R) (by grind) (h.t1_2_4))
      (scaleI (8 : R) (by grind) (h.t1_2_7))))
      (joinI (joinI (scaleI (56 : R) (by grind) (h.t1_5_7))
      (scaleI (56 : R) (by grind) (h.t1_6_9)))
      (joinI (scaleI (8 : R) (by grind) (h.t1_6_11))
      (scaleI (16 : R) (by grind) (h.t1_8_3))))))
      (joinI (joinI (joinI (scaleI (16 : R) (by grind) (h.t1_8_11))
      (joinI (scaleI (24 : R) (by grind) (h.t2_6_0))
      (scaleI (16 : R) (by grind) (h.t2_6_10))))
      (joinI (joinI (scaleI (8 : R) (by grind) (h.t2_8_5))
      (scaleI (40 : R) (by grind) (h.t2_8_10)))
      (joinI (scaleI (32 : R) (by grind) (h.t2_9_0))
      (scaleI (32 : R) (by grind) (h.t3_4_1)))))
      (joinI (joinI (scaleI (16 : R) (by grind) (h.t3_6_11))
      (joinI (scaleI (8 : R) (by grind) (h.t3_9_11))
      (scaleI (32 : R) (by grind) (h.t3_10_5))))
      (joinI (joinI (scaleI (48 : R) (by grind) (h.t4_5_2))
      (scaleI (16 : R) (by grind) (h.t4_5_7)))
      (joinI (scaleI (48 : R) (by grind) (h.t4_6_0))
      (scaleI (24 : R) (by grind) (h.t4_6_9)))))))
      (joinI (joinI (joinI (joinI (scaleI (32 : R) (by grind) (h.t4_10_0))
      (joinI (scaleI (16 : R) (by grind) (h.t4_10_2))
      (scaleI (32 : R) (by grind) (h.t4_11_1))))
      (joinI (joinI (scaleI (56 : R) (by grind) (h.t5_6_8))
      (scaleI (32 : R) (by grind) (h.t5_6_10)))
      (joinI (scaleI (8 : R) (by grind) (h.t5_11_3))
      (scaleI (40 : R) (by grind) (h.t7_8_3)))))
      (joinI (joinI (scaleI (8 : R) (by grind) (h.t7_8_5))
      (joinI (scaleI (72 : R) (by grind) (h.t7_9_4))
      (scaleI (40 : R) (by grind) (h.t7_10_2))))
      (joinI (joinI (scaleI (16 : R) (by grind) (h.t7_10_5))
      (scaleI (8 : R) (by grind) (h.t8_9_6)))
      (joinI (scaleI (48 : R) (by grind) (h.t8_9_11))
      (scaleI (40 : R) (by grind) (h.t9_10_0))))))
      (joinI (joinI (joinI (scaleI (24 : R) (by grind) (h.t9_10_6))
      (joinI (scaleI (32 : R) (by grind) (h.t10_11_6))
      (scaleI (5 : R) (by grind) (h.w0))))
      (joinI (joinI (scaleI (13 : R) (by grind) (h.w1))
      (scaleI (7 : R) (by grind) (h.w2)))
      (joinI (scaleI (21 : R) (by grind) (h.w3))
      (scaleI (5 : R) (by grind) (h.w4)))))
      (joinI (joinI (scaleI (9 : R) (by grind) (h.w5))
      (joinI (scaleI (5 : R) (by grind) (h.w6))
      (scaleI (11 : R) (by grind) (h.w7))))
      (joinI (joinI (scaleI (11 : R) (by grind) (h.w8))
      (scaleI (7 : R) (by grind) (h.w9)))
      (joinI (scaleI (3 : R) (by grind) (h.w10))
      (scaleI (19 : R) (by grind) (h.w11))))))))
  unfold total at hS
  grind only

private theorem combo (h : Tests d) (hS : 2097 < 100 * total d) :
    554*554 + 1000*(472*d 1 6 + 554*d 0 4 + 248*d 0 6 + 472*d 1 4) <
      472*(554+248) + 1000*(554*d 0 1 + 554*d 4 6) := by
  have aux := (joinI (joinI (joinI (joinI (joinI (scaleI (68048 : R) (by grind) (h.t0_5_2))
      (joinI (scaleI (26152 : R) (by grind) (h.t0_5_10))
      (scaleI (70448 : R) (by grind) (h.t0_7_2))))
      (joinI (joinI (scaleI (29752 : R) (by grind) (h.t0_7_4))
      (scaleI (63176 : R) (by grind) (h.t0_8_6)))
      (joinI (scaleI (24800 : R) (by grind) (h.t0_8_10))
      (scaleI (64144 : R) (by grind) (h.t0_11_9)))))
      (joinI (joinI (scaleI (23832 : R) (by grind) (h.t1_2_7))
      (joinI (scaleI (10096 : R) (by grind) (h.t1_5_3))
      (scaleI (69480 : R) (by grind) (h.t1_5_7))))
      (joinI (joinI (scaleI (95248 : R) (by grind) (h.t1_6_9))
      (scaleI (17528 : R) (by grind) (h.t1_6_11)))
      (joinI (scaleI (22360 : R) (by grind) (h.t1_8_3))
      (scaleI (20392 : R) (by grind) (h.t1_8_11))))))
      (joinI (joinI (joinI (scaleI (15552 : R) (by grind) (h.t2_3_5))
      (joinI (scaleI (38456 : R) (by grind) (h.t2_3_7))
      (scaleI (5880 : R) (by grind) (h.t2_6_0))))
      (joinI (joinI (scaleI (17952 : R) (by grind) (h.t2_6_10))
      (scaleI (2440 : R) (by grind) (h.t2_8_5)))
      (joinI (scaleI (6768 : R) (by grind) (h.t2_8_10))
      (scaleI (16560 : R) (by grind) (h.t2_9_0)))))
      (joinI (joinI (joinI (scaleI (29672 : R) (by grind) (h.t2_9_4))
      (scaleI (55944 : R) (by grind) (h.t3_4_1)))
      (joinI (scaleI (76832 : R) (by grind) (h.t3_4_7))
      (scaleI (15128 : R) (by grind) (h.t3_6_8))))
      (joinI (joinI (scaleI (50024 : R) (by grind) (h.t3_6_11))
      (scaleI (62752 : R) (by grind) (h.t3_9_1)))
      (joinI (scaleI (43832 : R) (by grind) (h.t3_10_5))
      (scaleI (49520 : R) (by grind) (h.t3_10_8)))))))
      (joinI (joinI (joinI (joinI (scaleI (68048 : R) (by grind) (h.t4_5_2))
      (joinI (scaleI (26152 : R) (by grind) (h.t4_5_7))
      (scaleI (36984 : R) (by grind) (h.t4_10_0))))
      (joinI (joinI (scaleI (63216 : R) (by grind) (h.t4_10_2))
      (scaleI (13112 : R) (by grind) (h.t4_11_1)))
      (joinI (scaleI (51032 : R) (by grind) (h.t4_11_9))
      (scaleI (10096 : R) (by grind) (h.t5_6_8)))))
      (joinI (joinI (joinI (scaleI (47080 : R) (by grind) (h.t5_6_10))
      (scaleI (33504 : R) (by grind) (h.t5_11_3)))
      (joinI (scaleI (24216 : R) (by grind) (h.t5_11_8))
      (scaleI (27120 : R) (by grind) (h.t7_8_3))))
      (joinI (joinI (scaleI (43832 : R) (by grind) (h.t7_8_5))
      (scaleI (60776 : R) (by grind) (h.t7_9_4)))
      (joinI (scaleI (35976 : R) (by grind) (h.t7_10_2))
      (scaleI (38920 : R) (by grind) (h.t7_11_1))))))
      (joinI (joinI (joinI (scaleI (17952 : R) (by grind) (h.t8_9_6))
      (joinI (scaleI (60776 : R) (by grind) (h.t9_10_0))
      (scaleI (16520 : R) (by grind) (h.t10_11_8))))
      (joinI (joinI (scaleI (6485 : R) (by grind) (h.w0))
      (scaleI (13661 : R) (by grind) (h.w1)))
      (joinI (scaleI (12927 : R) (by grind) (h.w2))
      (scaleI (15373 : R) (by grind) (h.w3)))))
      (joinI (joinI (joinI (scaleI (885 : R) (by grind) (h.w4))
      (scaleI (16003 : R) (by grind) (h.w5)))
      (joinI (scaleI (24861 : R) (by grind) (h.w6))
      (scaleI (8797 : R) (by grind) (h.w7))))
      (joinI (joinI (scaleI (26573 : R) (by grind) (h.w8))
      (scaleI (15605 : R) (by grind) (h.w9)))
      (joinI (scaleI (19997 : R) (by grind) (h.w10))
      (scaleI (28381 : R) (by grind) (h.w11))))))))
  unfold total at hS
  grind only
private theorem diff {a b : R} (h : a ≤ b) : 0 ≤ b-a := by grind
theorem bound (h : Tests d)
    (pt : d 0 1 * d 4 6 ≤ d 0 4 * d 1 6 + d 0 6 * d 1 4) :
    100 * total d ≤ 2097 := by
  apply Classical.byContradiction
  intro hn
  have hS : 2097 < 100 * total d := by grind
  have l := OrderedRing.mul_nonneg (diff (b0_1 h hS)) (diff (b4_6 h hS))
  have u := OrderedRing.mul_nonneg (diff (b0_4 h hS)) (diff (b1_6 h hS))
  have v := OrderedRing.mul_nonneg (diff (b0_6 h hS)) (diff (b1_4 h hS))
  have hs := joinI (joinI l u) v
  have eqn (a b c x y z : R) :
      (1000*a-554)*(1000*b-554) + (472-1000*x)*(1000*c-554) + (472-1000*y)*(1000*z-248) =
      1000000*(a*b) - 1000000*(x*c + y*z) + (554*554 + 1000*(472*c + 554*x + 248*y + 472*z)) -
        (472*(554+248) + 1000*(554*a + 554*b)) := by grind
  rw [eqn] at hs
  have hc := combo h hS
  grind only
#print axioms bound
end Icosa

namespace Icosa
variable {R : Type} [CommRing R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem icosahedron (d : V → V → R)
    (sym : ∀ i j, d i j = d j i)
    (tri : ∀ i j k, d i j ≤ d i k + d j k)
    (pt : ∀ i j k l, d i j * d k l ≤ d i k * d j l + d i l * d j k)
    (wheel : ∀ a b c e f g, 4 * (2 * (d a b + d a c + d a e + d a f + d a g) + d b c + d b e + d b f + d b g + d c e + d c f + d c g + d e f + d e g + d f g) ≤ 49) :
    100 * total d ≤ 2097 := by
  apply bound _ (pt 0 1 4 6)
  constructor
  · exact tri 0 1 4
  · exact tri 0 1 9
  · simpa only [sym 5 2] using tri 0 5 2
  · exact tri 0 5 10
  · simpa only [sym 7 2] using tri 0 7 2
  · simpa only [sym 7 4] using tri 0 7 4
  · simpa only [sym 8 6] using tri 0 8 6
  · exact tri 0 8 10
  · simpa only [sym 11 6] using tri 0 11 6
  · simpa only [sym 11 9] using tri 0 11 9
  · exact tri 1 2 4
  · exact tri 1 2 7
  · simpa only [sym 5 3] using tri 1 5 3
  · exact tri 1 5 7
  · exact tri 1 6 9
  · exact tri 1 6 11
  · simpa only [sym 8 3] using tri 1 8 3
  · exact tri 1 8 11
  · exact tri 2 3 5
  · exact tri 2 3 7
  · simpa only [sym 2 0, sym 6 0] using tri 2 6 0
  · exact tri 2 6 10
  · simpa only [sym 8 5] using tri 2 8 5
  · exact tri 2 8 10
  · simpa only [sym 2 0, sym 9 0] using tri 2 9 0
  · simpa only [sym 9 4] using tri 2 9 4
  · simpa only [sym 3 1, sym 4 1] using tri 3 4 1
  · exact tri 3 4 7
  · exact tri 3 6 8
  · exact tri 3 6 11
  · simpa only [sym 3 1, sym 9 1] using tri 3 9 1
  · exact tri 3 9 11
  · simpa only [sym 10 5] using tri 3 10 5
  · simpa only [sym 10 8] using tri 3 10 8
  · simpa only [sym 4 2, sym 5 2] using tri 4 5 2
  · exact tri 4 5 7
  · simpa only [sym 4 0, sym 6 0] using tri 4 6 0
  · exact tri 4 6 9
  · simpa only [sym 4 0, sym 10 0] using tri 4 10 0
  · simpa only [sym 4 2, sym 10 2] using tri 4 10 2
  · simpa only [sym 4 1, sym 11 1] using tri 4 11 1
  · simpa only [sym 11 9] using tri 4 11 9
  · exact tri 5 6 8
  · exact tri 5 6 10
  · simpa only [sym 5 3, sym 11 3] using tri 5 11 3
  · simpa only [sym 11 8] using tri 5 11 8
  · simpa only [sym 7 3, sym 8 3] using tri 7 8 3
  · simpa only [sym 7 5, sym 8 5] using tri 7 8 5
  · simpa only [sym 7 1, sym 9 1] using tri 7 9 1
  · simpa only [sym 7 4, sym 9 4] using tri 7 9 4
  · simpa only [sym 7 2, sym 10 2] using tri 7 10 2
  · simpa only [sym 7 5, sym 10 5] using tri 7 10 5
  · simpa only [sym 7 1, sym 11 1] using tri 7 11 1
  · simpa only [sym 7 3, sym 11 3] using tri 7 11 3
  · simpa only [sym 8 6, sym 9 6] using tri 8 9 6
  · exact tri 8 9 11
  · simpa only [sym 9 0, sym 10 0] using tri 9 10 0
  · simpa only [sym 9 6, sym 10 6] using tri 9 10 6
  · simpa only [sym 10 6, sym 11 6] using tri 10 11 6
  · simpa only [sym 10 8, sym 11 8] using tri 10 11 8
  · exact wheel 0 1 5 7 8 11
  · simpa only [sym 1 0] using wheel 1 0 2 5 6 8
  · simpa only [sym 2 1] using wheel 2 1 3 6 8 9
  · simpa only [sym 3 2] using wheel 3 2 4 6 9 10
  · simpa only [sym 4 3] using wheel 4 3 5 6 10 11
  · simpa only [sym 5 0, sym 5 1, sym 5 4] using wheel 5 0 1 4 6 11
  · simpa only [sym 6 1, sym 6 2, sym 6 3, sym 6 4, sym 6 5] using wheel 6 1 2 3 4 5
  · simpa only [sym 7 0] using wheel 7 0 8 9 10 11
  · simpa only [sym 8 0, sym 8 1, sym 8 2, sym 8 7] using wheel 8 0 1 2 7 9
  · simpa only [sym 9 2, sym 9 3, sym 9 7, sym 9 8] using wheel 9 2 3 7 8 10
  · simpa only [sym 10 3, sym 10 4, sym 10 7, sym 10 9] using wheel 10 3 4 7 9 11
  · simpa only [sym 11 0, sym 11 4, sym 11 5, sym 11 7, sym 11 10] using wheel 11 0 4 5 7 10
#print axioms icosahedron
end Icosa

namespace Icosa
variable {R : Type} [CommRing R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
def mass : List (V × R) → R
  | [] => 0
  | (_, w) :: t => w + mass t
def row (d : V → V → R) (i : V) : List (V × R) → R
  | [] => 0
  | (j, w) :: t => w * d i j + row d i t
def energy (d : V → V → R) (s : List (V × R)) : List (V × R) → R
  | [] => 0
  | (i, w) :: t => w * row d i s + energy d s t

/-- Copositivity of J - 2d in weighted-list form; repeated indices add their masses. -/
def Copositive (d : V → V → R) : Prop :=
  ∀ s : List (V × R), (∀ p ∈ s, 0 ≤ p.2) → 2 * energy d s s ≤ mass s * mass s

set_option maxHeartbeats 2000000 in
theorem upper (d : V → V → R) (diag : ∀ i, d i i = 0)
    (sym : ∀ i j, d i j = d j i)
    (tri : ∀ i j k, d i j ≤ d i k + d k j)
    (pt : ∀ i j k l, d i j * d k l ≤ d i k * d j l + d i l * d j k)
    (cop : Copositive d) : 100 * total d ≤ 2097 := by
  apply icosahedron d sym _ pt
  · intro a b c e f g
    have h := cop [(a,2), (b,1), (c,1), (e,1), (f,1), (g,1)] (by
      intro p hp
      simp only [List.mem_cons, List.not_mem_nil] at hp
      grind)
    simp only [energy, row, mass, diag, sym b a, sym c a, sym e a, sym f a, sym g a, sym c b, sym e b, sym f b, sym g b, sym e c, sym f c, sym g c, sym f e, sym g e, sym g f] at h
    grind only
  · intro i j k
    rw [sym j k]
    exact tri i j k
#print axioms upper
end Icosa
