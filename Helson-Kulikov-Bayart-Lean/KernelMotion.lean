import PolynomialProjection
noncomputable section
namespace Helson
open scoped ComplexConjugate
variable {p κ : ℝ} {w z : ℂ}

theorem exp_motion (x y : ℂ) :
    ‖Complex.exp x - Complex.exp y‖ ≤
      (‖Complex.exp x‖ + ‖Complex.exp y‖)*‖x-y‖ := by
  have hr : IsLinearMap ℝ Complex.re := Complex.reCLM.toLinearMap.isLinear
  apply (convex_halfSpace_le hr (max x.re y.re)).norm_image_sub_le_of_norm_deriv_le
  · exact fun u _ => (Complex.hasDerivAt_exp u).differentiableAt
  · intro u hu
    rw [(Complex.hasDerivAt_exp u).deriv,Complex.norm_exp,Complex.norm_exp,Complex.norm_exp]
    rcases le_max_iff.mp (show u.re ≤ max x.re y.re from hu) with h|h
    · exact (Real.exp_le_exp.mpr h).trans (le_add_of_nonneg_right (Real.exp_pos _).le)
    · exact (Real.exp_le_exp.mpr h).trans (le_add_of_nonneg_left (Real.exp_pos _).le)
  · exact le_max_right x.re y.re
  · exact le_max_left x.re y.re

theorem log_motion {x y : ℂ} {r : ℝ} (hr : 0 < r) (hx : r ≤ x.re) (hy : r ≤ y.re) :
    ‖Complex.log x - Complex.log y‖ ≤ r⁻¹*‖x-y‖ := by
  have hl : IsLinearMap ℝ Complex.re := Complex.reCLM.toLinearMap.isLinear
  have hd (u : ℂ) (hu : r ≤ u.re) :=
    Complex.hasDerivAt_log (Complex.mem_slitPlane_iff.mpr (Or.inl (hr.trans_le hu)))
  apply (convex_halfSpace_ge hl r).norm_image_sub_le_of_norm_deriv_le
  · exact fun u hu => (hd u hu).differentiableAt
  · intro u hu
    rw [(hd u hu).deriv,norm_inv]
    exact inv_anti₀ hr ((show r ≤ u.re from hu).trans (Complex.re_le_norm _))
  · exact hy
  · exact hx

def motionD (w z : ℂ) := 1 + conj (-w)*z

theorem motion_lower (hz : ‖z‖ ≤ 1) (w : ℂ) : 1-‖w‖ ≤ (motionD w z).re := by
  have h : ‖conj (-w)*z‖ ≤ ‖w‖ := by
    rw [norm_mul,Complex.norm_conj,norm_neg]
    exact mul_le_of_le_one_right (norm_nonneg _) hz
  rw [motionD,Complex.add_re,Complex.one_re]
  linarith [neg_le_abs (conj (-w)*z).re, Complex.abs_re_le_norm (conj (-w)*z)]

def preMotion (p κ : ℝ) (w z : ℂ) : ℂ :=
  ((Real.log (1-‖w‖^2) : ℂ) + (-Complex.log (motionD w z) - Complex.log (motionD w z))) *
    ((p/κ : ℝ) : ℂ)

def motionLog (κ : ℝ) (x : ℂ) := ((x.re*(κ/2-1) : ℝ) : ℂ) + x

theorem raw_exp_motion (p κ : ℝ) (hw : ‖w‖ < 1) (hz : ‖z‖ ≤ 1) :
    rawKernel p κ w z = Complex.exp (motionLog κ (preMotion p κ w z)) := by
  let D := motionD w z
  let c := 1-‖w‖^2
  have hc : 0 < c := by unfold c; nlinarith [norm_nonneg w]
  have hu : 0 < D.re := (sub_pos.mpr hw).trans_le (motion_lower hz w)
  have hd : D ≠ 0 := by intro h; simp [h] at hu
  have ha := abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hu))
  have hs : Complex.log (D^2)⁻¹ = -Complex.log D - Complex.log D := by
    have he : Complex.exp (-Complex.log D - Complex.log D) = (D^2)⁻¹ := by
      rw [sub_eq_add_neg,Complex.exp_add,Complex.exp_neg,Complex.exp_log hd,sq,mul_inv]
    rw [← he,Complex.log_exp]
    · rw [Complex.sub_im,Complex.neg_im,Complex.log_im]; linarith
    · rw [Complex.sub_im,Complex.neg_im,Complex.log_im]; linarith
  have he : ((c:ℂ)/D^2)^((p/κ : ℝ) : ℂ) = Complex.exp (preMotion p κ w z) := by
    rw [Complex.cpow_def_of_ne_zero (div_ne_zero (Complex.ofReal_ne_zero.mpr hc.ne')
      (pow_ne_zero 2 hd)),div_eq_mul_inv,Complex.log_ofReal_mul hc (inv_ne_zero (pow_ne_zero 2 hd)),hs]
    rfl
  change mazur κ (((c:ℂ)/D^2)^((p/κ : ℝ) : ℂ)) = _
  rw [he,mazur,mazurFactor,Complex.norm_exp,← Real.exp_mul,Complex.ofReal_exp,motionLog,Complex.exp_add]

theorem motion_linear (hk : 1 < κ) (hu : κ ≤ 2) (x y : ℂ) :
    ‖motionLog κ x - motionLog κ y‖ ≤ 2*‖x-y‖ := by
  have he : motionLog κ x - motionLog κ y =
      (((x-y).re*(κ/2-1) : ℝ) : ℂ) + (x-y) := by
    unfold motionLog
    rw [Complex.sub_re,sub_mul,Complex.ofReal_sub]
    ring
  rw [he,two_mul]
  refine (norm_add_le _ _).trans (add_le_add ?_ le_rfl)
  rw [Complex.norm_real,Real.norm_eq_abs,abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) (abs_le.mpr (by constructor <;> linarith))).trans
    (Complex.abs_re_le_norm _)

theorem motion_pre (hp : 1 < p) (hk : p ≤ κ) (x y w : ℂ) :
    ‖preMotion p κ w x - preMotion p κ w y‖ ≤
      2*‖Complex.log (motionD w x) - Complex.log (motionD w y)‖ := by
  unfold preMotion
  rw [← sub_mul,add_sub_add_left_eq_sub,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (div_nonneg (by linarith) (by linarith))]
  refine (mul_le_of_le_one_right (norm_nonneg _) (div_le_one_of_le₀ hk (by linarith))).trans ?_
  generalize Complex.log (motionD w x) = a
  generalize Complex.log (motionD w y) = b
  rw [show -a-a-(-b-b) = -(a-b) + -(a-b) by ring,two_mul,← norm_neg (a-b)]
  exact norm_add_le _ _

theorem kernel_motion (hp : 1 < p) (hk : p ≤ κ) (hu : κ ≤ 2)
    (hw : ‖w‖ < 1) (hz : ‖z‖ ≤ 1) (θ : ℝ) :
    ‖rawKernel p κ w z - rawKernel p κ w (turn θ z)‖ ≤
      8*‖w‖*(1-‖w‖^2)⁻¹*‖1-Complex.exp (θ*Complex.I)‖ *
      (‖rawKernel p κ w z‖ + ‖rawKernel p κ w (turn θ z)‖) := by
  have ht : ‖turn θ z‖ ≤ 1 := by rwa [turn_norm]
  rw [raw_exp_motion p κ hw hz,raw_exp_motion p κ hw ht,mul_comm _ (‖Complex.exp _‖ + _)]
  refine (exp_motion _ _).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  have hc : 0 < 1-‖w‖^2 := by nlinarith [norm_nonneg w]
  have h1 : (1-‖w‖)⁻¹ ≤ 2*(1-‖w‖^2)⁻¹ := by
    rw [← one_div,← div_eq_mul_inv]
    exact (div_le_div_iff₀ (by linarith) hc).mpr (by nlinarith [sq_nonneg (1-‖w‖)])
  have h2 := log_motion (sub_pos.mpr hw) (motion_lower hz w) (motion_lower ht w)
  have h3 : ‖motionD w z - motionD w (turn θ z)‖ ≤ ‖w‖*‖1-Complex.exp (θ*Complex.I)‖ := by
    unfold motionD
    rw [add_sub_add_left_eq_sub,← mul_sub,norm_mul,Complex.norm_conj,norm_neg,
      show z-turn θ z = (1-Complex.exp (θ*Complex.I))*z by rw [turn,sub_mul,one_mul],norm_mul]
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (norm_nonneg _) hz) (norm_nonneg _)
  refine (motion_linear (hp.trans_le hk) hu _ _).trans ?_
  refine (mul_le_mul_of_nonneg_left (motion_pre hp hk _ _ _) (by norm_num : (0:ℝ) ≤ 2)).trans ?_
  have h4 := h2.trans (mul_le_mul h1 h3 (norm_nonneg _) (by positivity))
  linarith only [h4]

#print axioms kernel_motion
end Helson
