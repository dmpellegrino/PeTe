module
public import Mathlib.Analysis.Convex.Integral
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public section
open MeasureTheory
open scoped BigOperators
namespace APSS

/-- Integrating a pointwise weighted finite power bound. The weights need not
depend on probability or independence; only the fixed weighted sum matters. -/
theorem integral_of_weighted_bound {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    (μ : Measure Ω) (π : ι → ℝ) (f : Ω → ℝ) (g : ι → Ω → ℝ)
    (M K : ℝ) (hM : 0 ≤ M) (hπ : ∀ i, 0 ≤ π i) (hπn : ∑ i, π i = 1)
    (hf : Integrable f μ) (hg : ∀ i, Integrable (g i) μ)
    (hbound : ∀ᵐ ω ∂μ, f ω ≤ M * ∑ i, π i * g i ω)
    (hK : ∀ i, (∫ ω, g i ω ∂μ) ≤ K) :
    (∫ ω, f ω ∂μ) ≤ M*K := by
  have Hint : Integrable (fun ω => ∑ i, π i*g i ω) μ :=
    integrable_finsetSum _ fun i _ => (hg i).const_mul (π i)
  have H := integral_mono_ae hf (Hint.const_mul M) hbound
  rw [integral_const_mul, integral_finsetSum _ (fun i _ => (hg i).const_mul (π i))] at H
  simp_rw [integral_const_mul] at H
  refine H.trans (mul_le_mul_of_nonneg_left ?_ hM)
  calc
    _ ≤ ∑ i, π i*K := Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hK i) (hπ i)
    _ = K := by rw [← Finset.sum_mul, hπn, one_mul]

/-- First moment dominated by the v-th moment on a probability space,
directly from Mathlib's integral Jensen inequality. -/
theorem first_le_power_moment {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (f : Ω → ℝ) (v : ℝ) (hv : 1 ≤ v)
    (hf0 : ∀ᵐ ω ∂μ, 0 ≤ f ω) (hf : Integrable f μ)
    (hfv : Integrable (fun ω => (f ω)^v) μ) :
    (∫ ω, f ω ∂μ) ≤ (∫ ω, (f ω)^v ∂μ)^(1/v) := by
  have hv0 : 0 < v := by linarith
  have H := (convexOn_rpow hv).map_integral_le
    (continuousOn_id.rpow_const (fun x _ => Or.inr hv0.le))
    isClosed_Ici hf0 hf hfv
  have h0 : 0 ≤ ∫ ω, f ω ∂μ := integral_nonneg_of_ae hf0
  have H' := Real.rpow_le_rpow (Real.rpow_nonneg h0 _) H (by positivity : 0 ≤ 1/v)
  rw [← Real.rpow_mul h0, mul_one_div_cancel hv0.ne', Real.rpow_one] at H'
  exact H'

#print axioms integral_of_weighted_bound
#print axioms first_le_power_moment
end APSS
