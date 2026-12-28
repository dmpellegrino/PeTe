import RosWeightedRowSymmetry
open Finset
namespace RosWeighted
noncomputable section

/-- Lyapunov to Lindeberg: an individual large term is controlled
by its pth power, with the exact factor a^(2-p). -/
theorem lindeberg_scalar (p a x : ℝ) (hp : 2 < p) (ha : 0 < a) (hx : 0 ≤ x) :
    (if a < x then x^2 else 0) ≤ a^(2-p)*x^p := by
  by_cases h : a < x
  · rw [if_pos h]
    have hx0 : 0 < x := ha.trans h
    have h1 := Real.rpow_le_rpow_of_nonpos ha h.le (by linarith : 2-p ≤ 0)
    calc
      _ = x^(2-p)*x^p := by
        rw [← Real.rpow_add hx0,show 2-p+p=2 by ring,Real.rpow_two]
      _ ≤ _ := mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hx _)
  · rw [if_neg h]
    exact mul_nonneg (Real.rpow_nonneg ha.le _) (Real.rpow_nonneg hx _)

theorem lindeberg_sum {I X : Type} [Fintype I] [Fintype X] [Nonempty X]
    (p a : ℝ) (hp : 2 < p) (ha : 0 < a) (v : I → X → ℝ) (hv : ∀ i x, 0 ≤ v i x) :
    ∑ i, (∑ x, if a < v i x then (v i x)^2 else 0)/(Fintype.card X:ℝ) ≤
      a^(2-p)*(∑ i, (∑ x, (v i x)^p)/(Fintype.card X:ℝ)) := by
  rw [mul_sum]
  apply sum_le_sum
  intro i hi
  rw [← mul_div_assoc,mul_sum]
  exact div_le_div_of_nonneg_right (sum_le_sum fun x _ => lindeberg_scalar p a (v i x) hp ha (hv i x)) (Nat.cast_nonneg _)

theorem truncation_variance_bound (p H : ℝ) (hp : 2 < p) (hH : 0 < H)
    (x : ℝ) (hx : 0 ≤ x) :
    (min x H)^p ≤ H^(p-2)*x^2 := by
  rcases eq_or_lt_of_le hx with hx0 | hx0
  · simp [← hx0,hH.le,Real.zero_rpow (by linarith : p ≠ 0)]
  · rcases le_total x H with h | h
    · rw [min_eq_left h]
      have he : x^p = x^(p-2)*x^2 := by rw [← Real.rpow_two,← Real.rpow_add hx0,show p-2+2=p by ring]
      rw [he]
      exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hx h (by linarith)) (sq_nonneg _)
    · rw [min_eq_right h]
      have he : H^p = H^(p-2)*H^2 := by rw [← Real.rpow_two,← Real.rpow_add hH,show p-2+2=p by ring]
      rw [he]
      exact mul_le_mul_of_nonneg_left (by nlinarith) (Real.rpow_nonneg hH.le _)

theorem truncated_variance_average {X E : Type} [Fintype X] [SeminormedAddCommGroup E]
    (p H : ℝ) (hp : 2 < p) (hH : 0 < H) (v : X → E) :
    rowAverage (truncatedNormPower p H) v ≤
      H^(p-2)*((∑ x, ‖v x‖^2)/(Fintype.card X:ℝ)) := by
  unfold rowAverage
  rw [← mul_div_assoc,mul_sum]
  exact div_le_div_of_nonneg_right (sum_le_sum fun x _ => truncation_variance_bound p H hp hH _ (norm_nonneg _)) (Nat.cast_nonneg _)

#print axioms lindeberg_sum
#print axioms truncated_variance_average
end
end RosWeighted
