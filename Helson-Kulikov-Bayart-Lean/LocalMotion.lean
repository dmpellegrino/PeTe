import PolynomialEarly
noncomputable section
namespace Helson
open MeasureTheory Real Set
open scoped ComplexConjugate
variable {n : ℕ} {p κ : ℝ} {w z : ℂ}

theorem radial_lower (hw : ‖w‖ < 1) (z : ℂ) : 1-‖z‖ ≤ (motionD w z).re := by
  have h : ‖conj (-w)*z‖ ≤ ‖z‖ := by
    rw [norm_mul,Complex.norm_conj,norm_neg]
    exact mul_le_of_le_one_left (norm_nonneg _) hw.le
  rw [motionD,Complex.add_re,Complex.one_re]
  linarith [neg_le_abs (conj (-w)*z).re, Complex.abs_re_le_norm (conj (-w)*z)]

theorem local_motion (hp : 1 < p) (hk : p ≤ κ) (hu : κ ≤ 2)
    (hw : ‖w‖ < 1) (hz : ‖z‖ < 1) {X : ℝ} (hx : radialDepth z ≤ X) (θ : ℝ) :
    ‖rawKernel p κ w z - rawKernel p κ w (turn θ z)‖ ≤
      8*exp X*‖1-Complex.exp (θ*Complex.I)‖ *
      (‖rawKernel p κ w z‖ + ‖rawKernel p κ w (turn θ z)‖) := by
  have ht : ‖turn θ z‖ ≤ 1 := by rw [turn_norm]; exact hz.le
  rw [raw_exp_motion p κ hw hz.le,raw_exp_motion p κ hw ht,mul_comm _ (‖Complex.exp _‖ + _)]
  refine (exp_motion _ _).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  have hc : 0 < 1-‖z‖^2 := by nlinarith [norm_nonneg z]
  have h1 : (1-‖z‖)⁻¹ ≤ 2*exp X := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (exp_le_exp.mpr hx) (by norm_num : (0:ℝ) ≤ 2))
    rw [depth_formula hz,exp_neg,exp_log hc,← one_div,← div_eq_mul_inv]
    exact (div_le_div_iff₀ (by linarith) hc).mpr (by nlinarith [sq_nonneg (1-‖z‖)])
  have ht' := radial_lower hw (turn θ z)
  rw [turn_norm] at ht'
  have h2 := log_motion (sub_pos.mpr hz) (radial_lower hw z) ht'
  have h3 : ‖motionD w z - motionD w (turn θ z)‖ ≤ ‖1-Complex.exp (θ*Complex.I)‖ := by
    unfold motionD
    rw [add_sub_add_left_eq_sub,← mul_sub,norm_mul,Complex.norm_conj,norm_neg,
      show z-turn θ z = (1-Complex.exp (θ*Complex.I))*z by rw [turn,sub_mul,one_mul],norm_mul]
    exact (mul_le_of_le_one_left (by positivity) hw.le).trans
      (mul_le_of_le_one_right (norm_nonneg _) hz.le)
  refine (motion_linear (hp.trans_le hk) hu _ _).trans ?_
  refine (mul_le_mul_of_nonneg_left (motion_pre hp hk _ _ _) (by norm_num : (0:ℝ) ≤ 2)).trans ?_
  have h4 := h2.trans (mul_le_mul h1 h3 (norm_nonneg _) (by positivity))
  linarith only [h4]

theorem local_motion_gap (hp : 1 < p) (hk : p ≤ κ) (hu : κ ≤ 2)
    (a : ClockData n p) (i : Fin (n+1)) (hw : ‖a.w i‖ < 1)
    (hb : a.B i = concreteKernel hp (hp.trans_le hk) hw)
    {t X : ℝ} (hs : a.innerSet t ⊆ {z | radialDepth z ≤ X}) (θ : ℝ) :
    oneGap (cutMap (a.inner_meas t) (a.B i)) θ ≤
      512*(exp X)^2*(1-cos θ)*‖cutMap (a.inner_meas t) (a.B i)‖^2 := by
  letI := bergman_probability hp
  let B := cutMap (a.inner_meas t) (a.B i)
  let D := 8*exp X*‖1-Complex.exp (θ*Complex.I)‖
  have hB : ⇑B =ᵐ[bergman p] (a.innerSet t).indicator (rawKernel p κ (a.w i)) := by
    unfold B
    rw [hb]
    filter_upwards [mask_ae (a.inner_meas t) (concreteKernel hp (hp.trans_le hk) hw),
      concrete_kernel_ae hp (hp.trans_le hk) hw] with z h k
    rw [h]
    by_cases hz : z ∈ a.innerSet t
    · rw [indicator_of_mem hz,indicator_of_mem hz,k]
    · rw [indicator_of_not_mem hz,indicator_of_not_mem hz]
  have hi := (memLp_two_iff_integrable_sq_norm (Lp.memLp B).aestronglyMeasurable).mp (Lp.memLp B)
  have ht := turn_bergman p θ
  have hj : Integrable (fun z => ‖B (turn θ z)‖^2) (bergman p) :=
    (ht.integrable_comp hi.aestronglyMeasurable).mpr hi
  have he : (∫ z, ‖B (turn θ z)‖^2 ∂bergman p) = ‖B‖^2 := by
    have e : (∫ z, ‖oneTurn p θ B z‖^2 ∂bergman p) = ‖B‖^2 := by
      rw [← lp_sq_integral,LinearIsometry.norm_map]
    refine Eq.trans ?_ e
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_compMeasurePreserving B ht] with z hz
    change oneTurn p θ B z = B (turn θ z) at hz
    rw [hz]
  rw [one_gap_formula hp]
  refine (integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => sq_nonneg _)
    ((hi.add hj).const_mul (2*D^2)) ?_).trans_eq ?_
  · filter_upwards [hB,ht.quasiMeasurePreserving.ae hB,disk_interior hp] with z hz hz' h
    change ‖B z - B (turn θ z)‖^2 ≤ 2*D^2*(‖B z‖^2+‖B (turn θ z)‖^2)
    change B (turn θ z) = _ at hz'
    have hr : turn θ z ∈ a.innerSet t ↔ z ∈ a.innerSet t := by
      simp [ClockData.innerSet,ClockData.depth,radialDepth,turn_norm]
    rw [hz,hz']
    by_cases he : z ∈ a.innerSet t
    · rw [indicator_of_mem he,indicator_of_mem (hr.mpr he)]
      refine (pow_le_pow_left₀ (norm_nonneg _) (local_motion hp hk hu hw h (hs he) θ) 2).trans ?_
      change (D*(_+_))^2 ≤ _
      rw [mul_pow]
      nlinarith only [mul_nonneg (sq_nonneg D)
        (sq_nonneg (‖rawKernel p κ (a.w i) z‖ - ‖rawKernel p κ (a.w i) (turn θ z)‖))]
    · simp [indicator,he,mt hr.mp he]
  · simp only [Pi.add_apply]
    rw [integral_const_mul,integral_add hi hj,he,← lp_sq_integral]
    unfold D B
    rw [norm_sub_rev, mul_pow, chord_sq]
    ring

#print axioms local_motion_gap
end Helson
