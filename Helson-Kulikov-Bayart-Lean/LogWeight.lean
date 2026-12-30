import Interior
import Change

noncomputable section
namespace Helson
open MeasureTheory
open scoped Real

/-- Absorb the logarithm into a Bergman density of smaller exponent. -/
theorem radial_log_bound {p : ℝ} (hp : 1 < p) {t : ℝ} (ht : 0 ≤ t) (hu : t < 1) :
    radialWeight p t * |Real.log ((1-t)^p)| ≤
      (2*p / ((p-1)/2)) * radialWeight ((p+1)/2) t := by
  have hx : 0 < 1-t := sub_pos.mpr hu
  have hp0 : 0 < p := by linarith
  have hd : 0 < (p-1)/2 := by linarith
  have hw : 0 ≤ radialWeight p t := mul_nonneg
    (div_nonneg (sub_nonneg.mpr hp.le) Real.pi_pos.le) (Real.rpow_nonneg hx.le _)
  have h := Real.log_le_rpow_div (inv_nonneg.mpr hx.le) hd
  rw [Real.log_inv, Real.inv_rpow hx.le, ← Real.rpow_neg hx.le] at h
  rw [Real.log_rpow hx, abs_mul, abs_of_pos hp0,
    abs_of_nonpos (Real.log_nonpos hx.le (by linarith))]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h hp0.le) hw).trans ?_
  unfold radialWeight
  rw [show (p+1)/2 - 2 = (p-2) + -((p-1)/2) by ring, Real.rpow_add hx]
  exact le_of_eq (by ring)

theorem disk_log_integrable {p : ℝ} (hp : 1 < p) :
    Integrable (fun z => Real.log (diskV p z)) (bergman p) := by
  have hb : 1 < (p+1)/2 := by linarith
  have hi : Integrable (fun z : ℂ => radialWeight ((p+1)/2) (‖z‖^2)) diskArea := by
    by_contra hn
    have h := bergman_mass hb
    rw [integral_undef hn] at h
    norm_num at h
  have m : Measurable (fun z : ℂ => ENNReal.ofReal (radialWeight p (‖z‖^2))) :=
    ((weight_meas p).comp (by fun_prop : Measurable (fun z : ℂ => ‖z‖^2))).ennreal_ofReal
  unfold bergman
  rw [integrable_withDensity_iff_integrable_smul' m
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  apply (hi.const_mul (2*p / ((p-1)/2))).mono'
  · apply Measurable.aestronglyMeasurable
    unfold radialWeight diskV
    fun_prop
  rw [diskArea_open]
  filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with z hz
  rw [Metric.mem_ball, dist_zero_right] at hz
  have hu : ‖z‖^2 < 1 := by nlinarith [norm_nonneg z]
  have hw : 0 ≤ radialWeight p (‖z‖^2) := mul_nonneg
    (div_nonneg (sub_nonneg.mpr hp.le) Real.pi_pos.le) (Real.rpow_nonneg (sub_nonneg.mpr hu.le) _)
  rw [Real.norm_eq_abs, smul_eq_mul, ENNReal.toReal_ofReal hw, abs_mul, abs_of_nonneg hw]
  exact radial_log_bound hp (sq_nonneg _) hu

#print axioms radial_log_bound
#print axioms disk_log_integrable
end Helson
