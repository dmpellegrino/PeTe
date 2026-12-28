module
public import APSS_AbsorptionHolder
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
public section
open MeasureTheory
open scoped ENNReal
namespace APSS

theorem lpNorm_nonneg_power_integral {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (f : Ω → ℝ) (r : ℝ) (hr : 0 < r)
    (hf : AEStronglyMeasurable f μ) (hf0 : ∀ ω, 0 ≤ f ω) :
    lpNorm f (ENNReal.ofReal r) μ = (∫ ω, (f ω)^r ∂μ)^(1/r) := by
  rw [lpNorm_eq_integral_norm_rpow_toReal (by simp [hr]) ENNReal.ofReal_ne_top hf,
    ENNReal.toReal_ofReal hr.le, one_div]
  congr 1
  exact integral_congr_ae (Filter.Eventually.of_forall fun ω => by
    change ‖f ω‖ ^ r = (f ω)^r
    rw [Real.norm_of_nonneg (hf0 ω)])

theorem lpNorm_power_scale {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (f : Ω → ℝ) (h q : ℝ) (hh : 0 < h) (hq : 0 < q)
    (hf : Measurable f) (hf0 : ∀ ω, 0 ≤ f ω) :
    lpNorm (fun ω => (f ω)^q) (ENNReal.ofReal h) μ =
      (lpNorm f (ENNReal.ofReal (h*q)) μ)^q := by
  rw [lpNorm_nonneg_power_integral μ _ h hh (hf.pow measurable_const).aestronglyMeasurable
      (fun ω => Real.rpow_nonneg (hf0 ω) _),
    lpNorm_nonneg_power_integral μ _ _ (mul_pos hh hq) hf.aestronglyMeasurable hf0]
  have he (ω : Ω) : ((f ω)^q)^h = (f ω)^(h*q) := by
    rw [← Real.rpow_mul (hf0 ω), mul_comm q h]
  simp_rw [he]
  rw [← Real.rpow_mul (integral_nonneg fun ω => Real.rpow_nonneg (hf0 ω) _)]
  congr 1
  field_simp

/-- Root form of the Hölder step, with exactly the exponents in V68. -/
theorem absorption_holder_norm {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (M D : Ω → ℝ) (h q : ℝ) (hh : 0 < h) (hq : 1 < q)
    (hM : Measurable M) (hD : Measurable D)
    (hM0 : ∀ ω, 0 ≤ M ω) (hD0 : ∀ ω, 0 ≤ D ω)
    (hMi : Integrable (fun ω => (M ω)^(h*q)) μ)
    (hDi : Integrable (fun ω => (D ω)^(h*q)) μ) :
    lpNorm (fun ω => (M ω)^(q-1)*D ω) (ENNReal.ofReal h) μ ≤
      (lpNorm M (ENNReal.ofReal (h*q)) μ)^(q-1) *
        lpNorm D (ENNReal.ofReal (h*q)) μ := by
  have hq0 : 0 < q := by linarith
  have hq1 : 0 < q-1 := by linarith
  have h0M : 0 ≤ ∫ ω, (M ω)^(h*q) ∂μ := integral_nonneg fun ω => Real.rpow_nonneg (hM0 ω) _
  have h0D : 0 ≤ ∫ ω, (D ω)^(h*q) ∂μ := integral_nonneg fun ω => Real.rpow_nonneg (hD0 ω) _
  rw [lpNorm_nonneg_power_integral μ (fun ω => (M ω)^(q-1)*D ω) h hh
    (show AEStronglyMeasurable (fun ω => (M ω)^(q-1)*D ω) μ from ((hM.pow measurable_const).mul hD).aestronglyMeasurable)
    (fun ω => mul_nonneg (Real.rpow_nonneg (hM0 ω) _) (hD0 ω)),
    lpNorm_nonneg_power_integral μ _ _ (mul_pos hh hq0) hM.aestronglyMeasurable hM0,
    lpNorm_nonneg_power_integral μ _ _ (mul_pos hh hq0) hD.aestronglyMeasurable hD0]
  have H := Real.rpow_le_rpow
    (integral_nonneg fun ω => Real.rpow_nonneg (mul_nonneg (Real.rpow_nonneg (hM0 ω) _) (hD0 ω)) _)
    (absorption_holder_power μ M D h q hh hq hM hD hM0 hD0 hMi hDi)
    (by positivity : 0 ≤ 1/h)
  refine H.trans_eq ?_
  rw [Real.mul_rpow (Real.rpow_nonneg h0M _) (Real.rpow_nonneg h0D _),
    ← Real.rpow_mul h0M, ← Real.rpow_mul h0D, ← Real.rpow_mul h0M]
  have he₁ : ((q-1)/q)*(1/h) = (1/(h*q))*(q-1) := by field_simp
  have he₂ : (1/q)*(1/h) = 1/(h*q) := by field_simp
  rw [he₁,he₂]

#print axioms lpNorm_nonneg_power_integral
#print axioms lpNorm_power_scale
#print axioms absorption_holder_norm
end APSS
