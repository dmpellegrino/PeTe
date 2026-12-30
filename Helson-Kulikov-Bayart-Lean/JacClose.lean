import DiskMap

noncomputable section
namespace Helson
open scoped ComplexConjugate

theorem jac_close {p : ℝ} (hp : 1 < p) (hu : p ≤ 2) {z x : ℂ}
    (hz : ‖z‖ ≤ 1/2) (hx : ‖x‖ ≤ 1) : |jac (-z) x ^ p - 1| ≤ 32*‖z‖ := by
  have hn := norm_nonneg z
  have h1 : 0 < 1-‖z‖ := by linarith
  have h2 : 0 < 1+‖z‖ := by positivity
  have h3 : 0 ≤ 1-‖z‖^2 := by nlinarith
  have h4 : ‖conj z*x‖ ≤ ‖z‖ := by
    rw [norm_mul, RCLike.norm_conj]
    exact mul_le_of_le_one_right hn hx
  have hd : 1-‖z‖ ≤ ‖1-conj z*x‖ := by
    have h := abs_norm_sub_norm_le (1:ℂ) (conj z*x)
    rw [norm_one] at h
    exact (sub_le_sub_left h4 1).trans ((le_abs_self _).trans h)
  have he : ‖1-conj z*x‖ ≤ 1+‖z‖ := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_one]
    exact add_le_add le_rfl h4
  have hlo : (1-‖z‖)/(1+‖z‖) ≤ jac (-z) x := by
    rw [jac, norm_neg, map_neg, neg_mul, ← sub_eq_add_neg]
    calc
      _ = (1-‖z‖^2)/(1+‖z‖)^2 := by field_simp; ring
      _ ≤ _ := div_le_div_of_nonneg_left h3 (pow_pos (h1.trans_le hd) _) (pow_le_pow_left₀
        (norm_nonneg _) he 2)
  have hhi : jac (-z) x ≤ (1+‖z‖)/(1-‖z‖) := by
    rw [jac, norm_neg, map_neg, neg_mul, ← sub_eq_add_neg]
    calc
      _ ≤ (1-‖z‖^2)/(1-‖z‖)^2 := div_le_div_of_nonneg_left h3 (pow_pos h1 _)
        (pow_le_pow_left₀ h1.le hd 2)
      _ = _ := by field_simp; ring
  have hp0 := zero_le_one.trans hp.le
  have ht : (1-‖z‖)/(1+‖z‖) ≤ 1 := div_le_one_of_le₀ (by linarith) h2.le
  have hs : 1 ≤ (1+‖z‖)/(1-‖z‖) := (one_le_div h1).mpr (by linarith)
  have h0 := div_pos h1 h2
  rw [abs_le, le_sub_iff_add_le, sub_le_iff_le_add]
  constructor
  · apply le_trans _ (Real.rpow_le_rpow h0.le hlo hp0)
    apply le_trans _ (Real.rpow_le_rpow_of_exponent_ge h0 ht hu)
    rw [Real.rpow_two, div_pow, le_div_iff₀ (pow_pos h2 2)]
    linarith [mul_le_mul_of_nonneg_left
      (show 1 ≤ (1+‖z‖)^2 by nlinarith) hn]
  · apply le_trans (Real.rpow_le_rpow (h0.le.trans hlo) hhi hp0)
    apply le_trans (Real.rpow_le_rpow_of_exponent_le hs hu)
    rw [Real.rpow_two, div_pow, div_le_iff₀ (pow_pos h1 2)]
    linarith [mul_le_mul_of_nonneg_left
      (show 1/4 ≤ (1-‖z‖)^2 by nlinarith [sq_nonneg (1/2-‖z‖)]) hn]

#print axioms jac_close
end Helson
