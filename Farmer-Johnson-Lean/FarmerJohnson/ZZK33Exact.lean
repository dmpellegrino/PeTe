import FarmerJohnson.K33Scalar
import FarmerJohnson.K33Test
import FarmerJohnson.K33WeightedLists

/-! Exact least constants of the weighted K_{3,3} test for every p ≥ 1. -/
open scoped BigOperators
namespace FarmerJohnson.K33

/-- The six within-side pairs all have distance two. -/
theorem side_numerator_eq (p : ℝ) : numerator sideWeights p = 6 * Real.rpow 2 p := by
  simp (disch := decide) only [numerator, sideWeights, graphDist, Fin.sum_univ_succ,
    Fin.sum_univ_zero, if_pos, if_neg, zero_mul, one_mul, add_zero, zero_add]
  norm_num
  ring

theorem side_denominator_pos (p : ℝ) (hp : 1 ≤ p) : 0 < denominator sideWeights p := by
  rw [side_denominator_eq p hp]
  exact mul_pos (by norm_num) (Real.rpow_pos_of_pos (by norm_num) _)

theorem side_test_equality (p : ℝ) (hp : 1 ≤ p) :
    numerator sideWeights p = 3 * denominator sideWeights p := by
  rw [side_numerator_eq p, side_denominator_eq p hp]
  ring

/-- Three is admissible and no smaller powered constant is admissible. -/
theorem poweredMatrix_isLeast (p : ℝ) (hp : 1 ≤ p) :
    IsLeast {C : ℝ | MatrixPoweredAdmissible p C} 3 := by
  refine ⟨?_, ?_⟩
  · exact fun w hw => numerator_le_three_denominator w hw p hp
  · intro C hC
    change MatrixPoweredAdmissible p C at hC
    have H := hC sideWeights sideWeights_nonneg
    rw [side_test_equality p hp] at H
    by_contra! hlt
    exact (not_lt_of_ge H) (mul_lt_mul_of_pos_right hlt (side_denominator_pos p hp))

/-- The same least powered constant for arbitrary finite weighted lists. -/
theorem poweredList_isLeast (p : ℝ) (hp : 1 ≤ p) :
    IsLeast {C : ℝ | ListPoweredAdmissible p C} 3 := by
  have H := poweredMatrix_isLeast p hp
  refine ⟨(poweredAdmissible_iff p 3).1 H.1, ?_⟩
  intro C hC
  exact H.2 ((poweredAdmissible_iff p C).2 hC)

/-- Infimum of all admissible powered constants. -/
noncomputable def poweredConstant (p : ℝ) : ℝ :=
  sInf {C : ℝ | ListPoweredAdmissible p C}

theorem poweredConstant_eq (p : ℝ) (hp : 1 ≤ p) : poweredConstant p = 3 :=
  (poweredList_isLeast p hp).csInf_eq

/-- Taking the nonnegative p-th roots in the powered estimate. -/
theorem ordinaryMatrix_admissible (p : ℝ) (hp : 1 ≤ p) :
    MatrixAdmissible p (Real.rpow 3 (1/p)) := by
  have hp0 : 0 < p := by linarith
  intro w hw
  have H := numerator_le_three_denominator w hw p hp
  have hRoot := Real.rpow_le_rpow (numerator_nonneg w hw p) H
    (show 0 ≤ 1/p by positivity)
  change (numerator w p)^(1/p) ≤ (3*denominator w p)^(1/p) at hRoot
  rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 3) (denominator_nonneg w hw p hp0)] at hRoot
  exact hRoot

/-- Three to the reciprocal p is the least ordinary admissible constant. -/
theorem ordinaryMatrix_isLeast (p : ℝ) (hp : 1 ≤ p) :
    IsLeast {C : ℝ | MatrixAdmissible p C} (Real.rpow 3 (1/p)) := by
  refine ⟨ordinaryMatrix_admissible p hp, ?_⟩
  intro C hC
  change MatrixAdmissible p C at hC
  have H := hC sideWeights sideWeights_nonneg
  have hEq : Real.rpow (numerator sideWeights p) (1/p) =
      Real.rpow 3 (1/p) * Real.rpow (denominator sideWeights p) (1/p) := by
    rw [side_test_equality p hp]
    exact Real.mul_rpow (by norm_num) (side_denominator_pos p hp).le
  rw [hEq] at H
  have hPos : 0 < Real.rpow (denominator sideWeights p) (1/p) :=
    Real.rpow_pos_of_pos (side_denominator_pos p hp) _
  by_contra! hlt
  exact (not_lt_of_ge H) (mul_lt_mul_of_pos_right hlt hPos)

/-- Least ordinary constant for all finite weighted Lipschitz tests. -/
theorem ordinaryList_isLeast (p : ℝ) (hp : 1 ≤ p) :
    IsLeast {C : ℝ | ListAdmissible p C} (Real.rpow 3 (1/p)) := by
  have H := ordinaryMatrix_isLeast p hp
  refine ⟨(admissible_iff p _).1 H.1, ?_⟩
  intro C hC
  exact H.2 ((admissible_iff p C).2 hC)

/-- Optimal ordinary constant of the original weighted test inequality. -/
noncomputable def ordinaryConstant (p : ℝ) : ℝ :=
  sInf {C : ℝ | ListAdmissible p C}

theorem ordinaryConstant_eq (p : ℝ) (hp : 1 ≤ p) :
    ordinaryConstant p = Real.rpow 3 (1/p) :=
  (ordinaryList_isLeast p hp).csInf_eq

end FarmerJohnson.K33

#print axioms FarmerJohnson.K33.side_numerator_eq
#print axioms FarmerJohnson.K33.side_denominator_pos
#print axioms FarmerJohnson.K33.side_test_equality
#print axioms FarmerJohnson.K33.poweredMatrix_isLeast
#print axioms FarmerJohnson.K33.poweredList_isLeast
#print axioms FarmerJohnson.K33.poweredConstant_eq
#print axioms FarmerJohnson.K33.ordinaryMatrix_admissible
#print axioms FarmerJohnson.K33.ordinaryMatrix_isLeast
#print axioms FarmerJohnson.K33.ordinaryList_isLeast
#print axioms FarmerJohnson.K33.ordinaryConstant_eq
