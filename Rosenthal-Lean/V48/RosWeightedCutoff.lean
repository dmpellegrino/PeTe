import RosWeightedTarget
open scoped ENNReal
open Finset
namespace RosWeighted
noncomputable section

/-- Absorbing the flat part in the cutoff test. -/
theorem cutoff_absorb {p L Z A : ℝ} (hp : 2 < p) (hL : 0 ≤ L)
    (hZ : 0 ≤ Z) (hA : 0 ≤ A) (hZL : Z^p ≤ L)
    (h : L ≤ A*Z + L/2) : L^(p-1) ≤ (2*A)^p := by
  have hp0 : 0 < p := by linarith
  by_cases hzero : L = 0
  · rw [hzero, Real.zero_rpow (by linarith : p-1 ≠ 0)]
    positivity
  have hpos : 0 < L := lt_of_le_of_ne hL (Ne.symm hzero)
  have hl : L ≤ 2*A*Z := by linarith
  have he := Real.rpow_le_rpow hL hl hp0.le
  rw [Real.mul_rpow (by positivity : 0 ≤ 2*A) hZ] at he
  have he' := he.trans (mul_le_mul_of_nonneg_left hZL (Real.rpow_nonneg (by positivity) _))
  have hpow : L^p = L^(p-1)*L := by
    rw [← Real.rpow_add_one hzero]
    congr 1
    ring
  rw [hpow] at he'
  exact le_of_mul_le_mul_right he' hpos

/-- The power of a test vector constant on the first k weighted products. -/
theorem flat_test_head {p w b : ℝ} (hp : 2 < p) (hw : 0 < w) (hb : 0 ≤ b)
    (hbw : b ≤ w^(2*p/(p-1))) : (b/w^2)^p ≤ b := by
  by_cases hb0 : b = 0
  · simp [hb0, Real.zero_rpow (by linarith : p ≠ 0)]
  have hbpos : 0 < b := lt_of_le_of_ne hb (Ne.symm hb0)
  have he := Real.rpow_le_rpow hb hbw (show 0 ≤ p-1 by linarith)
  rw [← Real.rpow_mul hw.le] at he
  have hmul : 2*p/(p-1)*(p-1) = 2*p := by
    field_simp [show p-1 ≠ 0 by linarith]
  rw [hmul] at he
  have hw2 : 0 < w^2 := by positivity
  rw [Real.div_rpow hb hw2.le, ← Real.rpow_natCast_mul hw.le]
  push_cast
  apply (div_le_iff₀ (Real.rpow_pos_of_pos hw _)).2
  calc
    b^p = b^(p-1)*b := by rw [← Real.rpow_add_one hb0]; congr 1; ring
    _ ≤ w^(2*p)*b := mul_le_mul_of_nonneg_right he hb
    _ = b*w^(2*p) := by ring

/-- The tail test has identical weighted second-moment and p-moment terms. -/
theorem flat_test_tail {p w : ℝ} (hp : 2 < p) (hw : 0 ≤ w) :
    (w^(2/(p-1)))^p = w^(2*p/(p-1)) ∧
    w^2*w^(2/(p-1)) = w^(2*p/(p-1)) := by
  have hp1 : p-1 ≠ 0 := by linarith
  constructor
  · rw [← Real.rpow_mul hw]
    congr 1
    field_simp
  · by_cases h : w = 0
    · subst w
      rw [Real.zero_rpow (by positivity : 2/(p-1) ≠ 0),
        Real.zero_rpow (by positivity : 2*p/(p-1) ≠ 0)]
      norm_num
    rw [← Real.rpow_two, ← Real.rpow_add (lt_of_le_of_ne hw (Ne.symm h))] -- fix positivity
    congr 1
    field_simp
    ring

#print axioms cutoff_absorb
#print axioms flat_test_head
#print axioms flat_test_tail
end
end RosWeighted
