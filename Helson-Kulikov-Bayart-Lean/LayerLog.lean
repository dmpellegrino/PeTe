import LayerMass
import LayerLogBase

noncomputable section
namespace Helson
open MeasureTheory Set

theorem layer_log {u : ℂ → ℝ} (mu : Measurable u)
    (hu : ∀ᵐ z ∂diskArea, u z ∈ Icc (0:ℝ) 1)
    (iu : Integrable (fun z => u z * tauWeight z) diskArea)
    (il : Integrable (fun z => (u z * Real.log (u z)) * tauWeight z) diskArea) :
    IntegrableOn (fun x => Real.log x * layerTail u x) (Ioc 0 1) volume ∧
    (∫ x in Ioc 0 1, Real.log x * layerTail u x) =
      ∫ z, (u z * Real.log (u z) - u z) * tauWeight z ∂diskArea := by
  letI : IsFiniteMeasure diskArea := isFiniteMeasure_restrict.mpr measure_closedBall_lt_top.ne
  have hi := logLayer_integrable mu hu iu il
  have hF (x : ℝ) :
      Real.log x * layerTail u x = ∫ z, logLayerKernel u z x ∂diskArea := by
    rw [layerTail, ← integral_const_mul]
    rfl
  simp_rw [hF]
  refine ⟨hi.integral_prod_right, ?_⟩
  refine (integral_integral_swap hi).symm.trans (integral_congr_ae ?_)
  filter_upwards [hu] with z hz
  exact logLayer_value hz

#print axioms layer_log
end Helson
