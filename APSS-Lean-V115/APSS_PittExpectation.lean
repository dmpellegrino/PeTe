import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

open MeasureTheory Set
open scoped BigOperators ENNReal
namespace APSS
noncomputable section
/-- Hölder's step for the extended nonnegative operator norm on a probability
space. It also applies to an unbounded matrix prior to its almost sure boundedness. -/
theorem pitt_lintegral_le_root {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (F : Ω → ℝ≥0∞)
    {r : ℝ} (hr : 1 < r) (hF : Measurable F) :
    (∫⁻ ω, F ω ∂μ) ≤ (∫⁻ ω, (F ω)^r ∂μ)^(1/r) := by
  have hr' : r.HolderConjugate (r/(r-1)) :=
    (Real.holderConjugate_iff_eq_conjExponent hr).2 rfl
  have H := ENNReal.lintegral_mul_le_Lp_mul_Lq μ hr' hF.aemeasurable
    (g := fun _ : Ω => (1 : ℝ≥0∞)) aemeasurable_const
  simpa only [Pi.mul_apply, mul_one, ENNReal.one_rpow, lintegral_const,
    measure_univ] using H

/-- The root estimate and expectation comparison in the manuscript.
The moment norm is stated as a nonnegative extended integral before the
almost-sure finiteness conclusion is used. -/
theorem pitt_infinite_expectation_of_power_bound {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (F : Ω → ℝ≥0∞)
    {r C : ℝ} (hr : 1 < r) (hC : 0 ≤ C) (hF : Measurable F)
    (h : (∫⁻ ω, (F ω)^r ∂μ) ≤ ENNReal.ofReal (C^r)) :
    (∫⁻ ω, F ω ∂μ) ≤ (∫⁻ ω, (F ω)^r ∂μ)^(1/r) ∧
    (∫⁻ ω, (F ω)^r ∂μ)^(1/r) ≤ ENNReal.ofReal C := by
  refine ⟨pitt_lintegral_le_root μ F hr hF,?_⟩
  have hr0 : 0 < r := by linarith
  have H := ENNReal.rpow_le_rpow h (by positivity : 0 ≤ 1/r)
  rw [← ENNReal.ofReal_rpow_of_nonneg hC hr0.le, ← ENNReal.rpow_mul,
    show r*(1/r)=1 by field_simp, ENNReal.rpow_one] at H
  exact H


#print axioms pitt_lintegral_le_root
#print axioms pitt_infinite_expectation_of_power_bound

end
end APSS
