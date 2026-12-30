import Means

noncomputable section
namespace Helson

/-- A tangent bound for the logarithmic factor in the cutoff. -/
theorem cutoff_sqrt_le {R : ℝ} (hr : 1 ≤ R) :
    Real.sqrt (cutoff R) ≤ Real.exp (Real.log R + 3/2) := by
  have hp : 0 < R := by linarith
  have hl := Real.log_nonneg hr
  have ha : 0 < 1 + Real.log R := by positivity
  have ht := Real.log_le_sub_one_of_pos (show 0 < (1+Real.log R)/4 by positivity)
  rw [Real.log_div ha.ne' (by norm_num), show (4:ℝ) = 2^2 by norm_num, Real.log_pow] at ht
  have hc : 0 < cutoff R := by unfold cutoff; positivity
  rw [← Real.log_le_log_iff (Real.sqrt_pos_of_pos hc) (Real.exp_pos _),
    Real.log_exp, Real.log_sqrt hc.le, cutoff, Real.log_mul hp.ne' (by positivity), Real.log_pow]
  norm_num at ht ⊢
  linarith [Real.log_two_lt_d9]

theorem scale_majorant {n : ℕ} (a K : Fin n → ℝ) (ha : ∀ j, 0 ≤ a j) (hk : ∀ j, 0 ≤ K j)
    {R : ℝ} (hr : 1 ≤ R) (eq : scale a K (1/R) = (Real.log R)^4) (t : ℝ) :
    Real.sqrt (cutoff R) * Real.exp (-(1/80)*scale a K (t^2)) ≤
      Real.sqrt (cutoff R) * Real.exp (-(cutoff R / 1280)*t^2) + Real.exp 4 := by
  by_cases h : Real.exp 1 ≤ R ∧ t^2 ≤ 1/R
  · have hb := scale_rank a K ha hk h.1 eq (sq_nonneg t)
    rw [min_eq_left h.2] at hb
    apply le_add_of_le_of_nonneg _ (Real.exp_pos _).le
    apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
    rw [Real.exp_le_exp]
    linarith
  apply le_add_of_nonneg_of_le (mul_nonneg (Real.sqrt_nonneg _) (Real.exp_pos _).le)
  apply le_trans (mul_le_mul_of_nonneg_right (cutoff_sqrt_le hr) (Real.exp_pos _).le)
  rw [← Real.exp_add, Real.exp_le_exp]
  by_cases he : Real.exp 1 ≤ R
  · have ht : 1/R ≤ t^2 := le_of_not_ge (fun hx => h ⟨he, hx⟩)
    have hb := scale_mono a K ha hk ht
    rw [eq] at hb
    linarith only [hb, sq_nonneg ((Real.log R)^2-7), sq_nonneg (7*Real.log R-20)]
  · have hl : Real.log R ≤ 1 := by
      have := Real.log_le_log (by linarith : 0 < R) (le_of_not_ge he)
      rwa [Real.log_exp] at this
    have hs : 0 ≤ scale a K (t^2) := Finset.sum_nonneg fun j _ =>
      mul_nonneg (ha j) (le_min zero_le_one (mul_nonneg (sq_nonneg _) (hk j)))
    linarith

#print axioms cutoff_sqrt_le
#print axioms scale_majorant
end Helson
