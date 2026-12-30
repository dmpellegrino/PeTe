import Means

noncomputable section
namespace Helson
open MeasureTheory
open scoped Real

/-- The angular mean identity, including the orbit of zero. -/
theorem turn_mean (f : ℂ → ℂ) (df : DifferentiableOn ℂ f (Metric.closedBall 0 1))
    {z : ℂ} (hz : ‖z‖ ≤ 1) :
    (∫ t in Set.Ioc (0:ℝ) (2*π), f (turn t z)) = (2*π : ℂ) * f 0 := by
  let F := fun u : ℂ => f (u*z)
  have hd : DifferentiableOn ℂ F (Metric.closedBall 0 1) := by
    refine df.comp (f := fun u : ℂ => u*z) (by fun_prop) ?_
    intro u hu
    rw [Metric.mem_closedBall, dist_zero_right] at hu ⊢
    rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) hz).trans hu
  have hc := hd.circleIntegral_sub_inv_smul (Metric.mem_ball_self zero_lt_one)
  rw [circleIntegral, intervalIntegral.integral_of_le Real.two_pi_pos.le] at hc
  have he (t : ℝ) : deriv (circleMap 0 1) t •
      ((circleMap 0 1 t - 0)⁻¹ • F (circleMap 0 1 t)) = Complex.I * f (turn t z) := by
    rw [deriv_circleMap, sub_zero, smul_eq_mul, smul_eq_mul, ← mul_assoc, mul_comm _ Complex.I,
      mul_assoc Complex.I, mul_inv_cancel₀ (by simp [circleMap]), mul_one]
    simp [F, circleMap, turn]
  simp_rw [he] at hc
  rw [integral_const_mul, smul_eq_mul, show F 0 = f 0 by simp [F]] at hc
  apply mul_left_cancel₀ Complex.I_ne_zero
  rw [hc]
  ring

/-- Rotation invariance transfers the angular mean identity to the weighted disk. -/
theorem bergman_mean {p : ℝ} (hp : 1 < p) (f : ℂ → ℂ) (mf : Measurable f)
    (df : DifferentiableOn ℂ f (Metric.closedBall 0 1)) (bf : ∀ z, ‖z‖ ≤ 1 → ‖f z‖ ≤ 1) :
    (∫ z, f z ∂bergman p) = f 0 := by
  letI := bergman_probability hp
  let μ : Measure ℝ := volume.restrict (Set.Ioc 0 (2*π))
  letI : IsFiniteMeasure μ := by unfold μ; infer_instance
  have hi : Integrable (Function.uncurry fun (t : ℝ) (z : ℂ) => f (turn t z))
      (μ.prod (bergman p)) := by
    refine (integrable_const (1 : ℝ)).mono' ?_ ?_
    · apply Measurable.aestronglyMeasurable
      apply mf.comp
      unfold turn
      fun_prop
    · have ha : ∀ᵐ x ∂μ.prod (bergman p), ‖x.2‖ ≤ 1 :=
        Measure.quasiMeasurePreserving_snd.ae (disk_ae p)
      filter_upwards [ha] with x hx
      exact bf (turn x.1 x.2) (by rwa [turn_norm])
  have ht (t : ℝ) : (∫ z, f (turn t z) ∂bergman p) = ∫ z, f z ∂bergman p := by
    have h := turn_bergman p t
    have e := integral_map h.measurable.aemeasurable (mf.aestronglyMeasurable
      (μ := Measure.map (turn t) (bergman p)))
    rw [h.map_eq] at e
    exact e.symm
  have h := integral_integral_swap hi
  simp_rw [ht] at h
  have he : (∫ z, (∫ t, f (turn t z) ∂μ) ∂bergman p) = (2*π : ℂ) * f 0 := by
    calc
      _ = ∫ _z, (2*π : ℂ) * f 0 ∂bergman p := by
        apply integral_congr_ae
        filter_upwards [disk_ae p] with z hz
        exact turn_mean f df hz
      _ = _ := by simp
  rw [he] at h
  unfold μ at h
  rw [← intervalIntegral.integral_of_le Real.two_pi_pos.le, intervalIntegral.integral_const,
    sub_zero, Complex.real_smul, Complex.ofReal_mul, Complex.ofReal_ofNat] at h
  exact mul_left_cancel₀ (by exact_mod_cast Real.two_pi_pos.ne' : (2*π : ℂ) ≠ 0) h

#print axioms turn_mean
#print axioms bergman_mean
end Helson
