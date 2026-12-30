import CubicCut

noncomputable section
namespace Helson
open MeasureTheory Set

def logLayerKernel (u : ℂ → ℝ) (z : ℂ) (x : ℝ) : ℝ :=
  Real.log x * (if x < u z then tauWeight z else 0)

theorem logLayer_indicator (u : ℂ → ℝ) (z : ℂ) :
    logLayerKernel u z = (Iio (u z)).indicator (fun x => Real.log x * tauWeight z) := by
  ext x
  simp only [logLayerKernel, Set.indicator, mem_Iio]
  split <;> simp

theorem logLayer_value {u : ℂ → ℝ} {z : ℂ} (hz : u z ∈ Icc (0:ℝ) 1) :
    (∫ x in Ioc (0:ℝ) 1, logLayerKernel u z x) =
      (u z * Real.log (u z) - u z) * tauWeight z := by
  rw [logLayer_indicator, integral_Ioc_eq_integral_Ioo, setIntegral_indicator measurableSet_Iio,
    Ioo_inter_Iio, min_eq_right hz.2, ← integral_Ioc_eq_integral_Ioo, integral_mul_const,
    ← intervalIntegral.integral_of_le hz.1, integral_log_from_zero]

theorem logLayer_integrable {u : ℂ → ℝ} (mu : Measurable u)
    (hu : ∀ᵐ z ∂diskArea, u z ∈ Icc (0:ℝ) 1)
    (iu : Integrable (fun z => u z * tauWeight z) diskArea)
    (il : Integrable (fun z => (u z * Real.log (u z)) * tauWeight z) diskArea) :
    Integrable (Function.uncurry (logLayerKernel u))
      (diskArea.prod (volume.restrict (Ioc (0:ℝ) 1))) := by
  have mh : Measurable (Function.uncurry (logLayerKernel u)) := by
    have mt : Measurable tauWeight := by unfold tauWeight; fun_prop
    exact (Real.measurable_log.comp measurable_snd).mul
      (Measurable.ite (measurableSet_lt measurable_snd (mu.comp measurable_fst))
        (mt.comp measurable_fst) measurable_const)
  apply (integrable_prod_iff mh.aestronglyMeasurable).mpr
  constructor
  · filter_upwards with z
    change IntegrableOn (logLayerKernel u z) (Ioc (0:ℝ) 1) volume
    rw [logLayer_indicator]
    have hi : IntegrableOn Real.log (Ioc (0:ℝ) 1) volume :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
        intervalIntegral.intervalIntegrable_log'
    exact (hi.integrable.mul_const _).indicator measurableSet_Iio
  apply (il.sub iu).neg.congr
  filter_upwards [hu] with z hz
  change -(u z * Real.log (u z) * tauWeight z - u z * tauWeight z) =
    ∫ x in Ioc (0:ℝ) 1, ‖logLayerKernel u z x‖
  rw [← sub_mul, ← logLayer_value hz, ← integral_neg]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
  have hn : logLayerKernel u z x ≤ 0 := by
    apply mul_nonpos_of_nonpos_of_nonneg (Real.log_nonpos hx.1.le hx.2)
    split
    · unfold tauWeight
      positivity
    · exact le_rfl
  rw [Real.norm_eq_abs, abs_of_nonpos hn]

#print axioms logLayer_indicator
#print axioms logLayer_value
#print axioms logLayer_integrable
end Helson
