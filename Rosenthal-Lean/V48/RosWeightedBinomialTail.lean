import RosWeightedIncidenceUnion
open Finset
namespace RosWeighted

/-- Generating-function bound for a truncated binomial sum. -/
theorem truncated_binomial (M b : ℕ) (hb : b ≤ M) (x : ℝ)
    (hx : 0 < x) (hx1 : x ≤ 1) :
    (∑ a ∈ range (b+1), (Nat.choose M a : ℝ)) * x^b ≤ Real.exp ((M : ℝ)*x) := by
  rw [sum_mul]
  calc
    _ ≤ ∑ a ∈ range (b+1), x^a * (Nat.choose M a : ℝ) := by
      apply sum_le_sum
      intro a ha
      rw [mul_comm (Nat.choose M a : ℝ)]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hx.le hx1 (by have := mem_range.mp ha; omega : a ≤ b)) (Nat.cast_nonneg _)
    _ ≤ ∑ a ∈ range (M+1), x^a * (Nat.choose M a : ℝ) := by
      apply sum_le_sum_of_subset_of_nonneg
      · exact range_mono (Nat.succ_le_succ hb)
      · intro a ha hna
        positivity
    _ = (x+1)^M := by
      rw [add_pow]
      simp
    _ ≤ (Real.exp x)^M := pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp x) _
    _ = _ := by rw [← Real.exp_nat_mul]

/-- The form used in the manuscript, with x = u/r^p. -/
theorem truncated_binomial_exp (M b : ℕ) (hb : b ≤ M) (x : ℝ)
    (hx : 0 < x) (hx1 : x ≤ 1) (hMx : (M : ℝ)*x ≤ b) :
    (∑ a ∈ range (b+1), (Nat.choose M a : ℝ)) ≤ (Real.exp 1 / x)^b := by
  have h := (truncated_binomial M b hb x hx hx1).trans (Real.exp_le_exp.mpr hMx)
  apply (le_of_mul_le_mul_right _ (pow_pos hx b))
  calc
    _ ≤ Real.exp (b : ℝ) := h
    _ = (Real.exp 1 / x)^b * x^b := by
      rw [← mul_pow, div_mul_cancel₀ _ hx.ne', ← Real.exp_nat_mul, mul_one]

#print axioms truncated_binomial_exp
end RosWeighted
