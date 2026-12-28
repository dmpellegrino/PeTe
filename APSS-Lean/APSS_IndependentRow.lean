module
public import Mathlib.Probability.Moments.Variance
public import Mathlib.Analysis.Convex.Integral
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
public section
open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal
namespace APSS

/-- Exact second moment for independent centered square-integrable entries.
Mathlib's variance-of-a-sum theorem avoids expanding all cross terms. -/
theorem independent_centered_second_moment {Ω ι : Type*} [MeasurableSpace Ω]
    [Fintype ι] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : ι → Ω → ℝ) (x : ι → ℝ) (hX : ∀ j, MemLp (X j) 2 μ)
    (hind : iIndepFun X μ) (hcenter : ∀ j, (∫ ω, X j ω ∂μ) = 0) :
    (∫ ω, (∑ j, x j*X j ω)^2 ∂μ) =
      ∑ j, (x j)^2 * ∫ ω, (X j ω)^2 ∂μ := by
  classical
  let Y : ι → Ω → ℝ := fun j ω => x j*X j ω
  have hY (j : ι) : MemLp (Y j) 2 μ := (hX j).const_mul (x j)
  have hYi : ∀ j, Integrable (Y j) μ := fun j => (hY j).integrable (by norm_num)
  have hS : MemLp (∑ j, Y j) 2 μ :=
    memLp_finsetSum' _ fun j _ => hY j
  have hYcenter : ∀ j, (∫ ω, Y j ω ∂μ) = 0 := by
    intro j
    simp [Y, integral_const_mul, hcenter]
  have hSc : (∫ ω, (∑ j, Y j) ω ∂μ) = 0 := by
    simp only [Finset.sum_apply]
    rw [integral_finsetSum _ (fun j _ => hYi j)]
    simp [hYcenter]
  have H := IndepFun.variance_sum (s := (Finset.univ : Finset ι))
    (fun j _ => hY j)
    (fun j _ k _ hjk => (hind.indepFun hjk).comp
      (measurable_const.mul measurable_id) (measurable_const.mul measurable_id) :
      (↑(Finset.univ : Finset ι) : Set ι).Pairwise fun j k => IndepFun (Y j) (Y k) μ)
  rw [variance_of_integral_eq_zero hS.aemeasurable hSc] at H
  simp only [Finset.sum_apply] at H
  have he (j : ι) : variance (Y j) μ = (x j)^2*(∫ ω, (X j ω)^2 ∂μ) := by
    rw [show Y j = (fun ω => x j*X j ω) from rfl, variance_const_mul,
      variance_of_integral_eq_zero (hX j).aemeasurable (hcenter j)]
  simp_rw [he] at H
  exact H

/-- Lower moments are bounded by the second moment, with constant one. -/
theorem lower_moment_of_two {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (U : Ω → ℝ)
    (hU : MemLp U 2 μ) (q : ℝ) (hq : 0 < q) (hq2 : q ≤ 2) :
    (∫ ω, |U ω|^q ∂μ) ≤ (∫ ω, (U ω)^2 ∂μ)^(q/2) := by
  have hv : 1 ≤ 2/q := (le_div_iff₀ hq).2 (by simpa using hq2)
  have hv0 : 0 < 2/q := by positivity
  have hEq (ω : Ω) : (|U ω|^q)^(2/q) = (U ω)^2 := by
    rw [← Real.rpow_mul (abs_nonneg _)]
    rw [show q*(2/q) = 2 by field_simp, Real.rpow_two, sq_abs]
  have hUp : MemLp U (ENNReal.ofReal q) μ :=
    hU.mono_exponent (by simpa using ENNReal.ofReal_le_ofReal hq2)
  have hFi : Integrable (fun ω => |U ω|^q) μ := by
    simpa [Real.norm_eq_abs, ENNReal.toReal_ofReal hq.le] using
      hUp.integrable_norm_rpow (by simp [hq]) ENNReal.ofReal_ne_top
  have hFi' : Integrable ((fun t : ℝ => t^(2/q)) ∘ fun ω => |U ω|^q) μ := by
    change Integrable (fun ω => (|U ω|^q)^(2/q)) μ
    simp_rw [hEq]
    exact hU.integrable_sq
  have H := (convexOn_rpow hv).map_integral_le
    (continuousOn_id.rpow_const (fun _ _ => Or.inr hv0.le)) isClosed_Ici
    (Filter.Eventually.of_forall (fun ω => show |U ω|^q ∈ Set.Ici 0 from Real.rpow_nonneg (abs_nonneg _) _))
    hFi hFi'
  simp only [hEq] at H
  have hf0 : 0 ≤ ∫ ω, |U ω|^q ∂μ := integral_nonneg fun _ => Real.rpow_nonneg (abs_nonneg _) _
  have H' := Real.rpow_le_rpow (Real.rpow_nonneg hf0 _) H (by positivity : 0 ≤ q/2)
  rw [← Real.rpow_mul hf0, show (2/q)*(q/2) = 1 by field_simp, Real.rpow_one] at H'
  exact H'

/-- The row estimate (row) of V68, including the independent-row
variance step and the lower-moment estimate. -/
theorem independent_row_power_estimate {Ω ι : Type*} [MeasurableSpace Ω]
    [Fintype ι] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : ι → Ω → ℝ) (x a : ι → ℝ)
    (hX : ∀ j, MemLp (X j) 2 μ) (hind : iIndepFun X μ)
    (hcenter : ∀ j, (∫ ω, X j ω ∂μ) = 0)
    (hvar : ∀ j, (∫ ω, (X j ω)^2 ∂μ) ≤ (a j)^2)
    (q : ℝ) (hq : 0 < q) (hq2 : q ≤ 2) :
    (∫ ω, |∑ j, x j*X j ω|^q ∂μ) ≤ (∑ j, (a j)^2*(x j)^2)^(q/2) := by
  have hU : MemLp (fun ω => ∑ j, x j*X j ω) 2 μ :=
    memLp_finsetSum _ fun j _ => (hX j).const_mul (x j)
  refine (lower_moment_of_two μ _ hU q hq hq2).trans ?_
  rw [independent_centered_second_moment μ X x hX hind hcenter]
  apply Real.rpow_le_rpow
    (Finset.sum_nonneg fun j _ => mul_nonneg (sq_nonneg _) (integral_nonneg fun _ => sq_nonneg _))
    _ (by positivity)
  apply Finset.sum_le_sum
  intro j _
  rw [mul_comm ((a j)^2)]
  exact mul_le_mul_of_nonneg_left (hvar j) (sq_nonneg _)

#print axioms independent_centered_second_moment
#print axioms lower_moment_of_two
#print axioms independent_row_power_estimate
end APSS
