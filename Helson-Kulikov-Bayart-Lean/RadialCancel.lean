import CircleMean

noncomputable section
namespace Helson
open MeasureTheory
open scoped Real

theorem weighted_complex_integrable (H : ℂ → ℂ) (dh : DifferentiableOn ℂ H (Metric.closedBall 0 1))
    (F : ℂ → ℝ) (mf : Measurable F) (bf : ∃ C : ℝ, ∀ z : ℂ, ‖z‖ ≤ 1 → ‖F z‖ ≤ C) :
    Integrable (fun z => (F z : ℂ) * H z) diskArea := by
  letI : IsFiniteMeasure diskArea := isFiniteMeasure_restrict.mpr
    (measure_closedBall_lt_top.ne)
  obtain ⟨C,hC⟩ := bf
  obtain ⟨M,hM⟩ := ((isCompact_closedBall (0:ℂ) 1).image_of_continuousOn dh.continuousOn.norm).bddAbove
  apply (integrable_const (C*M)).mono'
  · exact (Complex.continuous_ofReal.measurable.comp mf).aestronglyMeasurable.mul
      (dh.continuousOn.aestronglyMeasurable Metric.isClosed_closedBall.measurableSet)
  · unfold diskArea
    filter_upwards [ae_restrict_mem Metric.isClosed_closedBall.measurableSet] with z hz
    have hn : ‖z‖ ≤ 1 := by rwa [Metric.mem_closedBall, dist_zero_right] at hz
    rw [norm_mul, Complex.norm_real]
    exact mul_le_mul (hC z hn) (hM ⟨z,hz,rfl⟩) (norm_nonneg _) ((norm_nonneg _).trans (hC z hn))

theorem weighted_real_integrable (H : ℂ → ℂ) (dh : DifferentiableOn ℂ H (Metric.closedBall 0 1))
    (F : ℂ → ℝ) (mf : Measurable F) (bf : ∃ C : ℝ, ∀ z : ℂ, ‖z‖ ≤ 1 → ‖F z‖ ≤ C) :
    Integrable (fun z => F z * (H z).re) diskArea := by
  have h := (weighted_complex_integrable H dh F mf bf).re
  change Integrable (fun z => ((F z : ℂ) * H z).re) diskArea at h
  simpa only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] using h

theorem radial_cancel (H : ℂ → ℂ) (dh : DifferentiableOn ℂ H (Metric.closedBall 0 1))
    (h0 : H 0 = 0) (F : ℂ → ℝ) (mf : Measurable F)
    (bf : ∃ C : ℝ, ∀ z : ℂ, ‖z‖ ≤ 1 → ‖F z‖ ≤ C) (hf : ∀ t z, F (turn t z) = F z) :
    (∫ z, F z * (H z).re ∂diskArea) = 0 := by
  letI : IsFiniteMeasure diskArea := isFiniteMeasure_restrict.mpr
    (measure_closedBall_lt_top.ne)
  let μ : Measure ℝ := volume.restrict (Set.Ioc 0 (2*π))
  letI : IsFiniteMeasure μ := by unfold μ; infer_instance
  let f := fun z => (F z : ℂ) * H z
  have hi : Integrable f diskArea := weighted_complex_integrable H dh F mf bf
  have hd : ∀ᵐ z ∂diskArea, ‖z‖ ≤ 1 := by
    unfold diskArea
    filter_upwards [ae_restrict_mem Metric.isClosed_closedBall.measurableSet] with z hz
    rwa [Metric.mem_closedBall, dist_zero_right] at hz
  let U := fun x : ℝ × ℂ => turn x.1 x.2
  have cu : Continuous U := by unfold U turn; fun_prop
  have mj : AEStronglyMeasurable (f ∘ U) (μ.prod diskArea) := by
    have hD : Set.MapsTo U (Set.univ ×ˢ Metric.closedBall 0 1) (Metric.closedBall 0 1) := by
      intro x hx
      simpa only [U, Metric.mem_closedBall, dist_zero_right, turn_norm] using hx.2
    have hm : AEStronglyMeasurable (H ∘ U) (μ.prod diskArea) := by
      unfold diskArea
      rw [← Measure.restrict_univ (μ := μ), Measure.prod_restrict]
      exact (dh.continuousOn.comp cu.continuousOn hD).aestronglyMeasurable
        (MeasurableSet.univ.prod Metric.isClosed_closedBall.measurableSet)
    exact (Complex.continuous_ofReal.measurable.comp (mf.comp cu.measurable)).aestronglyMeasurable.mul hm
  have hj : Integrable (f ∘ U) (μ.prod diskArea) := by
    apply (integrable_prod_iff mj).mpr
    constructor
    · filter_upwards with t
      exact ((turn_area t).integrable_comp hi.aestronglyMeasurable).mpr hi
    · have he (t : ℝ) : (∫ z, ‖f (turn t z)‖ ∂diskArea) = ∫ z, ‖f z‖ ∂diskArea := by
        have e := integral_map (turn_area t).measurable.aemeasurable
          (show AEStronglyMeasurable (fun z => ‖f z‖) (Measure.map (turn t) diskArea) by
            rw [(turn_area t).map_eq]
            exact hi.norm.aestronglyMeasurable)
        rw [(turn_area t).map_eq] at e
        exact e.symm
      change Integrable (fun t => ∫ z, ‖f (turn t z)‖ ∂diskArea) μ
      simp_rw [he]
      exact integrable_const _
  have ht (t : ℝ) : (∫ z, f (turn t z) ∂diskArea) = ∫ z, f z ∂diskArea := by
    have e := integral_map (turn_area t).measurable.aemeasurable
      (show AEStronglyMeasurable f (Measure.map (turn t) diskArea) by
        rw [(turn_area t).map_eq]
        exact hi.aestronglyMeasurable)
    rw [(turn_area t).map_eq] at e
    exact e.symm
  have hh := integral_integral_swap (f := fun t z => f (turn t z)) hj
  simp_rw [ht] at hh
  have he : (∫ z, (∫ t, f (turn t z) ∂μ) ∂diskArea) = 0 := by
    refine Eq.trans (b := ∫ _z, (0 : ℂ) ∂diskArea) ?_ (by simp)
    apply integral_congr_ae
    filter_upwards [hd] with z hz
    unfold f μ
    simp_rw [hf, integral_const_mul, turn_mean H dh hz, h0, mul_zero]
  rw [he] at hh
  unfold μ at hh
  rw [← intervalIntegral.integral_of_le Real.two_pi_pos.le, intervalIntegral.integral_const,
    sub_zero, Complex.real_smul, mul_eq_zero, or_iff_right (Complex.ofReal_ne_zero.mpr Real.two_pi_pos.ne')] at hh
  have hr := integral_re hi
  rw [hh] at hr
  change (∫ z, ((F z : ℂ) * H z).re ∂diskArea) = (0 : ℂ).re at hr
  simpa only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.zero_re] using hr

#print axioms weighted_complex_integrable
#print axioms weighted_real_integrable
#print axioms radial_cancel
end Helson
