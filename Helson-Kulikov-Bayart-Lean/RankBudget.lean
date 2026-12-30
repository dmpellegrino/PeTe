import PolynomialTest
noncomputable section
namespace Helson
open Real
variable {n : ℕ} {R : ℝ} {w : Fin n → ℂ}

def rankWeight (R K : ℝ) := if R < K then rankCoeff K else 0

theorem rank_ratio {K : ℝ} (hk : 1 ≤ K) :
    (log K / (1+log K))^4 ≤ 1-K⁻¹ := by
  have hp := zero_lt_one.trans_le hk
  have hl := log_nonneg hk
  have ha : 0 < 1+log K := by positivity
  have hb : log K / (1+log K) ≤ 1-K⁻¹ := by
    rw [div_le_iff₀ ha]
    apply le_of_mul_le_mul_left _ hp
    have he : K*( (1-K⁻¹)*(1+log K)) = (K-1)*(1+log K) := by
      rw [← mul_assoc,mul_sub,mul_one,mul_inv_cancel₀ hp.ne']
    rw [he]
    linarith [log_le_sub_one_of_pos hp]
  exact (pow_le_of_le_one (div_nonneg hl ha.le)
    (hb.trans (sub_le_self _ (inv_nonneg.mpr hp.le))) (by decide : (4:ℕ) ≠ 0)).trans hb

theorem weight_term (hw : ∀ j, ‖w j‖ < 1) (hr : 1 ≤ R) (j : Fin n) :
    rankWeight R (diskK w j) * (log R)^4 ≤
      radii w j * min 1 (1/R * diskK w j) := by
  have hk := diskK_ge hw j
  have hp := zero_lt_one.trans_le hr
  unfold rankWeight
  split
  · rename_i hj
    rw [one_div,inv_mul_eq_div,min_eq_left ((one_le_div hp).mpr hj.le),mul_one,
      rankCoeff,inv_mul_eq_div,← div_pow]
    have ha := log_nonneg hk
    refine (pow_le_pow_left₀ (div_nonneg (log_nonneg hr) (by positivity))
      (div_le_div_of_nonneg_right (log_le_log hp hj.le) (by positivity)) 4).trans ?_
    simpa [diskK,radii] using rank_ratio hk
  · rw [zero_mul]
    exact mul_nonneg (sq_nonneg _) (le_min zero_le_one
      (mul_nonneg (one_div_pos.mpr hp).le (zero_le_one.trans hk)))

theorem rank_budget (hw : ∀ j, ‖w j‖ < 1) (hr : 1 ≤ R)
    (he : scale (radii w) (diskK w) (1/R) = (log R)^4) :
    (∑ j, rankWeight R (diskK w j)) ≤ 1 := by
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun j _ => weight_term hw hr j)
  rw [← Finset.sum_mul,← scale,he] at hs
  rcases hr.eq_or_lt with h|h
  · subst R
    have hz (j) : radii w j = 0 := by
      have hm (i) : min 1 (1/(1:ℝ)*diskK w i) = 1 := by simpa using min_eq_left (diskK_ge hw i)
      simp only [scale,hm,mul_one,log_one,zero_pow (by decide : (4:ℕ) ≠ 0)] at he
      exact (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => show 0 ≤ radii w i from sq_nonneg _)).mp
        he j (Finset.mem_univ j)
    have hw1 (j) : diskK w j = 1 := by
      change (1-radii w j)⁻¹ = 1
      rw [hz,sub_zero,inv_one]
    simp [rankWeight,hw1]
  · exact le_of_mul_le_mul_right (hs.trans_eq (one_mul _).symm) (pow_pos (log_pos h) _)

#print axioms rank_budget
end Helson
