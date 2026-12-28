import FarmerJohnson.K33Triangles
import FarmerJohnson.K33GapReduction
import FarmerJohnson.ZZK33Exact

/-! The squared Lipschitz 2-summing norm of the orthogonal triangle
map is exactly 9/8, for arbitrary nonnegative finite matrix weights. -/

open scoped BigOperators

namespace FarmerJohnson.K33

noncomputable def triangleNumerator (w : Fin 6 → Fin 6 → ℝ) : ℝ :=
  ∑ i : Fin 6, ∑ j : Fin 6, w i j * dist (triangleMap i) (triangleMap j)^2

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
private theorem test_squared_count : ∀ i j : Fin 6,
    (∑ s : Fin 6, (testInt s i - testInt s j)^2) =
      (if i = j then 0 else if i.val/3 = j.val/3 then 8 else 6 : ℤ) := by
  decide

theorem triangle_pointwise (i j : Fin 6) :
    (8/9 : ℝ) * dist (triangleMap i) (triangleMap j)^2 ≤
      (6 : ℝ)⁻¹ * ∑ s : Fin 6, |scalarTest s i - scalarTest s j|^2 := by
  rw [triangleMap_dist_sq]
  simp only [sq_abs]
  have hc : (∑ s : Fin 6, (scalarTest s i-scalarTest s j)^2) =
      (if i = j then 0 else if i.val/3 = j.val/3 then 8 else 6 : ℝ) := by
    unfold scalarTest
    by_cases he : i = j
    · simp [he]
    by_cases hs : i.val/3 = j.val/3
    · have h := test_squared_count i j
      rw [if_neg he, if_pos hs] at h
      rw [if_neg he, if_pos hs]
      exact_mod_cast h
    · have h := test_squared_count i j
      rw [if_neg he, if_neg hs] at h
      rw [if_neg he, if_neg hs]
      exact_mod_cast h
  rw [hc]
  by_cases he : i = j
  · simp [triangleSquaredDistance, he]
  by_cases hs : i.val/3 = j.val/3 <;> norm_num [triangleSquaredDistance, he, hs]

theorem triangleNumerator_upper (w : Fin 6 → Fin 6 → ℝ)
    (hw : ∀ i j, 0 ≤ w i j) :
    triangleNumerator w ≤ (9/8 : ℝ) * denominator w 2 := by
  have h := denominator_ge_of_finite_family
    (fun i j : Fin 6 => (graphDist i j : ℝ))
    (fun i j : Fin 6 => dist (triangleMap i) (triangleMap j))
    w hw 2 (by norm_num) (8/9 : ℝ) scalarTest
    scalarTest_contraction (by
      intro i j
      simpa [Fintype.card_fin, Real.rpow_natCast] using triangle_pointwise i j)
  change (8/9 : ℝ) * (∑ i : Fin 6, ∑ j : Fin 6,
    w i j * Real.rpow (dist (triangleMap i) (triangleMap j)) 2) ≤ denominator w 2 at h
  have hp (x : ℝ) : Real.rpow x 2 = x^2 := Real.rpow_two x
  simp only [hp] at h
  change (8/9 : ℝ) * triangleNumerator w ≤ denominator w 2 at h
  linarith

theorem triangleNumerator_side : triangleNumerator sideWeights = 9 := by
  simp (disch := decide) only [triangleNumerator, triangleMap_dist_sq, sideWeights,
    triangleSquaredDistance, Fin.sum_univ_succ, Fin.sum_univ_zero,
    if_pos, if_neg, zero_mul, one_mul, add_zero, zero_add]
  norm_num

theorem triangleDenominator_side : denominator sideWeights 2 = 8 := by
  rw [side_denominator_eq 2 (by norm_num)]
  norm_num

def TrianglePoweredAdmissible (C : ℝ) : Prop :=
  ∀ w : Fin 6 → Fin 6 → ℝ, (∀ i j, 0 ≤ w i j) →
    triangleNumerator w ≤ C * denominator w 2

theorem trianglePowered_isLeast :
    IsLeast {C : ℝ | TrianglePoweredAdmissible C} (9/8 : ℝ) := by
  refine ⟨triangleNumerator_upper, ?_⟩
  intro C hC
  have h := hC sideWeights sideWeights_nonneg
  rw [triangleNumerator_side, triangleDenominator_side] at h
  linarith

theorem trianglePoweredConstant_eq :
    sInf {C : ℝ | TrianglePoweredAdmissible C} = (9/8 : ℝ) :=
  trianglePowered_isLeast.csInf_eq

end FarmerJohnson.K33

#print axioms FarmerJohnson.K33.triangle_pointwise
#print axioms FarmerJohnson.K33.triangleNumerator_upper
#print axioms FarmerJohnson.K33.triangleNumerator_side
#print axioms FarmerJohnson.K33.triangleDenominator_side
#print axioms FarmerJohnson.K33.trianglePowered_isLeast
#print axioms FarmerJohnson.K33.trianglePoweredConstant_eq
