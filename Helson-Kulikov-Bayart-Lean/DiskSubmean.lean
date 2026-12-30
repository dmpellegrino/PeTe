import CircleMean
import ProductLog

noncomputable section
namespace Helson
open MeasureTheory
open scoped Real

/-- A holomorphic comparison on the unit circle gives an angular submean bound. -/
theorem turn_submean (v : ℂ → ℝ) (z : ℂ) (G : ℂ → ℂ)
    (dG : DiffContOnCl ℂ G (Metric.ball 0 1)) (h0 : v 0 ≤ ‖G 0‖)
    (hs : ∀ u : ℂ, ‖u‖ = 1 → ‖G u‖ = v (u*z)) :
    2*π * v 0 ≤ ∫ t in Set.Ioc (0:ℝ) (2*π), v (turn t z) := by
  have hc := dG.circleIntegral_sub_inv_smul (Metric.mem_ball_self zero_lt_one)
  rw [circleIntegral, intervalIntegral.integral_of_le Real.two_pi_pos.le] at hc
  have he (t : ℝ) : deriv (circleMap 0 1) t •
      ((circleMap 0 1 t - 0)⁻¹ • G (circleMap 0 1 t)) = Complex.I * G (circleMap 0 1 t) := by
    rw [deriv_circleMap, sub_zero, smul_eq_mul, smul_eq_mul, ← mul_assoc, mul_comm _ Complex.I,
      mul_assoc Complex.I, mul_inv_cancel₀ (by simp [circleMap]), mul_one]
  simp_rw [he] at hc
  rw [integral_const_mul, smul_eq_mul] at hc
  have hG : (∫ t in Set.Ioc (0:ℝ) (2*π), G (circleMap 0 1 t)) = (2*π : ℂ) * G 0 := by
    apply mul_left_cancel₀ Complex.I_ne_zero
    rw [hc]
    ring
  have hb (t : ℝ) : ‖G (circleMap 0 1 t)‖ = v (turn t z) := by
    rw [hs _ (by simp [circleMap])]
    simp [circleMap, turn]
  calc
    _ ≤ 2*π * ‖G 0‖ := mul_le_mul_of_nonneg_left h0 Real.two_pi_pos.le
    _ = ‖(2*π : ℂ) * G 0‖ := by
      rw [norm_mul, ← Complex.ofReal_ofNat, ← Complex.ofReal_mul,
        Complex.norm_real, Real.norm_of_nonneg Real.two_pi_pos.le]
    _ = ‖∫ t in Set.Ioc (0:ℝ) (2*π), G (circleMap 0 1 t)‖ := by rw [hG]
    _ ≤ ∫ t in Set.Ioc (0:ℝ) (2*π), ‖G (circleMap 0 1 t)‖ := norm_integral_le_integral_norm _
    _ = _ := by simp_rw [hb]

/-- The comparison may depend on the radius and requires no measurable selection. -/
theorem disk_submean {p : ℝ} (hp : 1 < p) (v : ℂ → ℝ) (mv : Measurable v)
    (cv : ContinuousOn v (Metric.closedBall 0 1))
    (h : ∀ z : ℂ, ‖z‖ ≤ 1 → ∃ G : ℂ → ℂ, DiffContOnCl ℂ G (Metric.ball 0 1) ∧
      v 0 ≤ ‖G 0‖ ∧ ∀ u : ℂ, ‖u‖ = 1 → ‖G u‖ = v (u*z)) :
    v 0 ≤ ∫ z, v z ∂bergman p := by
  letI := bergman_probability hp
  let μ : Measure ℝ := volume.restrict (Set.Ioc 0 (2*π))
  letI : IsFiniteMeasure μ := by unfold μ; infer_instance
  obtain ⟨M, bM⟩ := ((isCompact_closedBall (0:ℂ) 1).image_of_continuousOn cv.norm).bddAbove
  have hi : Integrable (Function.uncurry fun (t : ℝ) (z : ℂ) => v (turn t z))
      (μ.prod (bergman p)) := by
    refine (integrable_const M).mono' ?_ ?_
    · apply Measurable.aestronglyMeasurable
      apply mv.comp
      unfold turn
      fun_prop
    · have ha : ∀ᵐ x ∂μ.prod (bergman p), ‖x.2‖ ≤ 1 :=
        Measure.quasiMeasurePreserving_snd.ae (disk_ae p)
      filter_upwards [ha] with x hx
      apply bM
      refine ⟨turn x.1 x.2, ?_, rfl⟩
      rwa [Metric.mem_closedBall, dist_zero_right, turn_norm]
  have ht (t : ℝ) : (∫ z, v (turn t z) ∂bergman p) = ∫ z, v z ∂bergman p := by
    have hr := turn_bergman p t
    have e := integral_map hr.measurable.aemeasurable (mv.aestronglyMeasurable
      (μ := Measure.map (turn t) (bergman p)))
    rw [hr.map_eq] at e
    exact e.symm
  have hf := integral_integral_swap hi
  simp_rw [ht] at hf
  unfold μ at hf
  rw [← intervalIntegral.integral_of_le Real.two_pi_pos.le, intervalIntegral.integral_const,
    sub_zero, smul_eq_mul] at hf
  refine le_of_mul_le_mul_left ?_ Real.two_pi_pos
  rw [hf]
  calc
    _ = ∫ _z, 2*π * v 0 ∂bergman p := by simp
    _ ≤ _ := by
      apply integral_mono_ae (integrable_const _) hi.integral_prod_right
      filter_upwards [disk_ae p] with z hz
      obtain ⟨G, dG, h0, hs⟩ := h z hz
      exact turn_submean v z G dG h0 hs

#print axioms turn_submean
#print axioms disk_submean
end Helson
