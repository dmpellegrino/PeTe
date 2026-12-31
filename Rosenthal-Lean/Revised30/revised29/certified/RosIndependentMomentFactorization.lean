import RosIndependentMomentCore
import Mathlib.Probability.Integration

open MeasureTheory ProbabilityTheory
open scoped BigOperators

namespace RosIndependentMomentCore

variable {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- In the positive-sum increment, the new variable is independent of the
previous partial sum. The mixed expectation therefore factors. -/
theorem mixed_product_factorization
    (Y : ι → Ω → ℝ) (hInd : iIndepFun Y μ) (hMeas : ∀ i, Measurable (Y i))
    (hpos : ∀ i ω, 0 ≤ Y i ω) (s : Finset ι) (i : ι) (hi : i ∉ s) (q : ℝ) (hq : 1 ≤ q) :
    (∫ ω, (∑ j ∈ s, Y j ω)^(q-1)*Y i ω ∂μ) =
        (∫ ω, (∑ j ∈ s, Y j ω)^(q-1) ∂μ) * (∫ ω, Y i ω ∂μ) := by
  let S : Ω → ℝ := ∑ j ∈ s, Y j
  have hSInd : IndepFun S (Y i) μ :=
    hInd.indepFun_finset_sum_of_not_mem hMeas hi
  have hr : Measurable (fun x : ℝ => x^(q-1)) := (Real.continuous_rpow_const (sub_nonneg.mpr hq)).measurable
  have hSI := hSInd.comp hr measurable_id
  have hSp : 0 ≤ S := by
    intro ω
    simp only [S,Finset.sum_apply]
    exact Finset.sum_nonneg (fun j _ => hpos j ω)
  have hSm : Measurable S := by
    have heq : S = (fun ω => ∑ j ∈ s, Y j ω) := by
      funext ω
      simp only [S,Finset.sum_apply]
    rw [heq]
    exact Finset.measurable_sum s (fun j _ => hMeas j)
  have hprod := hSI.integral_mul_of_nonneg
    (fun ω => Real.rpow_nonneg (hSp ω) _)
    (hpos i) (hr.comp hSm).aemeasurable (hMeas i).aemeasurable
  simpa only [Function.comp_def,Pi.mul_def,id_eq,S,Finset.sum_apply] using hprod

#print axioms mixed_product_factorization
end RosIndependentMomentCore
