import TwoEnergies
noncomputable section
namespace Helson
open Real
open scoped ComplexConjugate
variable {κ : ℝ}

theorem heinz_cross (hk : 1 < κ) (hu : κ ≤ 2) (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    κ * (mazurFactor κ b)^2 * (a*b) ≤ (2-κ)*a^κ +
      2*(κ-1)*(mazurFactor κ a * mazurFactor κ b)*(a*b) := by
  rcases ha.eq_or_lt with e|ha
  · rw [← e,zero_mul,mul_zero,mul_zero,add_zero]
    exact mul_nonneg (sub_nonneg.mpr hu) (rpow_nonneg le_rfl _)
  rcases hb.eq_or_lt with e|hb
  · rw [← e,mul_zero,mul_zero,mul_zero,add_zero]
    exact mul_nonneg (sub_nonneg.mpr hu) (rpow_nonneg ha.le _)
  have hp : 0 < κ := by linarith
  have h := mul_le_mul_of_nonneg_left (heinz_side hk hu ha hb) hp.le
  rw [← mazur_size hk ha.le,← mazur_size hk hb.le] at h
  have e : (mazurFactor κ b)^2*b = b^(κ-1) := by
    rw [mazur_sq hb.le,← rpow_add_one hb.ne']
    ring_nf
  rw [← e] at h
  field_simp at h
  linarith only [h]

theorem mazur_remainder (hk : 1 < κ) (hu : κ ≤ 2) (z w : ℂ) :
    (κ-1)*‖mazur κ z - mazur κ w‖^2 ≤
      2*(‖z‖^κ - ‖w‖^κ - κ*(powerDual κ w * (z-w)).re) := by
  have h0 : 0 ≤ κ-1 := by linarith
  have hx := rpow_nonneg (norm_nonneg z) κ
  have hy := rpow_nonneg (norm_nonneg w) κ
  rw [mul_sub (powerDual κ w),Complex.sub_re,powerDual_self hk]
  by_cases hn : (powerDual κ w * z).re ≤ 0
  · have h := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le (mazur κ z) (mazur κ w)) 2
    have h' : ‖mazur κ z - mazur κ w‖^2 ≤ 2*(‖z‖^κ + ‖w‖^κ) := by
      rw [← mazur_norm_sq hk z,← mazur_norm_sq hk w]
      nlinarith only [h,sq_nonneg (‖mazur κ z‖-‖mazur κ w‖)]
    nlinarith only [mul_le_mul_of_nonneg_left h' h0,mul_nonpos_of_nonneg_of_nonpos
      (show 0 ≤ κ by linarith) hn,mul_nonneg (sub_nonneg.mpr hu) hx]
  have ep : (powerDual κ w * z).re = (mazurFactor κ ‖w‖)^2 * (z * conj w).re := by
    rw [powerDual,mazur_sq (norm_nonneg _)]
    simp only [Complex.mul_re,Complex.mul_im,Complex.conj_re,Complex.conj_im,
      Complex.ofReal_re,Complex.ofReal_im]
    ring
  rw [ep] at hn ⊢
  have hc : 0 < (z * conj w).re := pos_of_mul_pos_right (lt_of_not_ge hn) (sq_nonneg _)
  have hb : (z * conj w).re ≤ ‖z‖*‖w‖ := by
    simpa only [norm_mul,RCLike.norm_conj] using Complex.re_le_norm (z * conj w)
  have he : ‖mazur κ z - mazur κ w‖^2 = ‖z‖^κ + ‖w‖^κ -
      2*(mazurFactor κ ‖z‖ * mazurFactor κ ‖w‖)*(z * conj w).re := by
    rw [← mazur_norm_sq hk z,← mazur_norm_sq hk w]
    unfold mazur
    simp only [Complex.sq_norm,Complex.normSq_apply,Complex.mul_re,Complex.mul_im,
      Complex.sub_re,Complex.sub_im,Complex.conj_re,Complex.conj_im,Complex.ofReal_re,Complex.ofReal_im]
    ring
  rw [he]
  have h := heinz_cross hk hu _ _ (norm_nonneg z) (norm_nonneg w)
  have h1 : κ*(mazurFactor κ ‖w‖)^2*(z * conj w).re ≤ (2-κ)*‖z‖^κ +
      2*(κ-1)*(mazurFactor κ ‖z‖ * mazurFactor κ ‖w‖)*(z * conj w).re := by
    apply le_of_mul_le_mul_right _ (hc.trans_le hb)
    linarith only [mul_le_mul_of_nonneg_right h hc.le,
      mul_le_mul_of_nonneg_left hb (mul_nonneg (sub_nonneg.mpr hu) hx)]
  have h2 := mul_nonneg h0 (sq_nonneg ‖mazur κ z - mazur κ w‖)
  rw [he] at h2
  linarith only [h1,h2]

#print axioms mazur_remainder
end Helson
