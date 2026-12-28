import APSS_GridBlockNorm
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

open MeasureTheory ProbabilityTheory GaussianMeasure
open scoped BigOperators NNReal ENNReal
namespace APSS
noncomputable section
set_option maxHeartbeats 1000000

/-- A centered exponential is bounded by the even power series and its
linear term. This avoids symmetrization on a second probability space. -/
theorem exp_le_two_cosh_sub_one_add (x : ℝ) :
    Real.exp x ≤ 2*Real.cosh x-1+x := by
  rw [Real.cosh_eq]
  linarith [Real.add_one_le_exp (-x)]

/-- The factorial estimate which turns sqrt(k) moment growth into a
Gaussian cosh series. -/
theorem even_factorial_bound (k : ℕ) :
    (Nat.factorial k:ℝ)*(k:ℝ)^k ≤ (Nat.factorial (2*k):ℝ) := by
  have H := Nat.factorial_mul_pow_sub_le_factorial (n := k) (m := 2*k) (by omega)
  have hk : 2*k-k = k := by omega
  rw [hk] at H
  exact_mod_cast H

/-- A real variable whose even moments are bounded by (2*k*a^2)^k has an
integrable cosh, with Gaussian exponential growth. -/
theorem cosh_of_even_moments {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (U : Ω → ℝ)
    (hU : Measurable U) (a : ℝ)
    (hi : ∀ k : ℕ, Integrable (fun w => (U w)^(2*k)) μ)
    (hm : ∀ k : ℕ, (∫ w, (U w)^(2*k) ∂μ) ≤ (2*(k:ℝ)*a^2)^k)
    (t : ℝ) :
    Integrable (fun w => Real.cosh (t*U w)) μ ∧
      (∫ w, Real.cosh (t*U w) ∂μ) ≤ Real.exp (2*a^2*t^2) := by
  let f := fun (k : ℕ) w => (t*U w)^(2*k)/(Nat.factorial (2*k):ℝ)
  let b := fun k : ℕ => (2*a^2*t^2)^k/(Nat.factorial k:ℝ)
  have hf0 (k : ℕ) (w : Ω) : 0 ≤ f k w := by
    dsimp [f]
    rw [pow_mul]
    positivity
  have hb0 (k : ℕ) : 0 ≤ b k := by dsimp [b]; positivity
  have hfi (k : ℕ) : Integrable (f k) μ := by
    simp only [f,mul_pow]
    exact ((hi k).const_mul (t^(2*k))).div_const _
  have hbound (k : ℕ) : (∫ w, f k w ∂μ) ≤ b k := by
    have ht : 0 ≤ t^(2*k) := by rw [pow_mul]; positivity
    have hn : (0:ℝ) < (Nat.factorial (2*k):ℝ) := by positivity
    have hk : (0:ℝ) < (Nat.factorial k:ℝ) := by positivity
    simp only [f,mul_pow,integral_div,integral_const_mul]
    refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hm k) ht) hn.le).trans ?_
    dsimp [b]
    have H := even_factorial_bound k
    apply (div_le_div_iff₀ hn hk).mpr
    have hfactor : t^(2*k)*(2*(k:ℝ)*a^2)^k*(Nat.factorial k:ℝ) =
          (2*a^2*t^2)^k*((Nat.factorial k:ℝ)*(k:ℝ)^k) := by
      rw [pow_mul]
      simp only [mul_pow]
      ring
    rw [hfactor]
    exact mul_le_mul_of_nonneg_left H (by positivity)
  have hb : Summable b := Real.summable_pow_div_factorial _
  have hsum (w : Ω) : HasSum (fun k => f k w) (Real.cosh (t*U w)) :=
    Real.hasSum_cosh _
  have hlin : (∫⁻ w, ENNReal.ofReal (Real.cosh (t*U w)) ∂μ) ≤
      ENNReal.ofReal (Real.exp (2*a^2*t^2)) := by
    have hpoint (w : Ω) : ENNReal.ofReal (Real.cosh (t*U w)) =
        ∑' k, ENNReal.ofReal (f k w) := by
      rw [← (hsum w).tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun k => hf0 k w) (hsum w).summable]
    simp_rw [hpoint]
    rw [lintegral_tsum (fun k => ((hfi k).aemeasurable.ennreal_ofReal))]
    calc
      _ ≤ ∑' k, ENNReal.ofReal (b k) := by
        apply ENNReal.tsum_le_tsum
        intro k
        rw [← ofReal_integral_eq_lintegral_ofReal (hfi k) (Filter.Eventually.of_forall (hf0 k))]
        exact ENNReal.ofReal_le_ofReal (hbound k)
      _ = _ := by
        rw [← ENNReal.ofReal_tsum_of_nonneg hb0 hb]
        congr 1
        rw [Real.exp_eq_exp_ℝ,NormedSpace.exp_eq_tsum ℝ]
        simp [b,div_eq_inv_mul]
  have hcos : Integrable (fun w => Real.cosh (t*U w)) μ := by
    refine ⟨(Real.continuous_cosh.measurable.comp (measurable_const.mul hU)).aestronglyMeasurable,?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun w => (Real.cosh_pos _).le)]
    exact lt_of_le_of_lt hlin ENNReal.ofReal_lt_top
  refine ⟨hcos,?_⟩
  rw [← ENNReal.ofReal_le_ofReal_iff (Real.exp_nonneg _),
    ofReal_integral_eq_lintegral_ofReal hcos (Filter.Eventually.of_forall fun w => (Real.cosh_pos _).le)]
  exact hlin

/-- Even moment bounds imply a sub-Gaussian MGF for a centered variable.
The argument is valid at a=0 as well. -/
theorem subgaussian_of_even_moments {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (U : Ω → ℝ)
    (hU : Measurable U) (a : ℝ) (hUi : Integrable U μ) (hmean : ∫ w, U w ∂μ = 0)
    (hi : ∀ k : ℕ, Integrable (fun w => (U w)^(2*k)) μ)
    (hm : ∀ k : ℕ, (∫ w, (U w)^(2*k) ∂μ) ≤ (2*(k:ℝ)*a^2)^k) :
    HasSubgaussianMGF U ⟨8*a^2,by positivity⟩ μ := by
  have H (t : ℝ) := cosh_of_even_moments μ U hU a hi hm t
  let F := fun (t : ℝ) w => 2*Real.cosh (t*U w)-1+t*U w
  have hFi (t : ℝ) : Integrable (F t) μ :=
    (((H t).1.const_mul 2).sub (integrable_const 1)).add (hUi.const_mul t)
  have hdom (t : ℝ) (w : Ω) : Real.exp (t*U w) ≤ F t w :=
    exp_le_two_cosh_sub_one_add _
  have hEi (t : ℝ) : Integrable (fun w => Real.exp (t*U w)) μ :=
    (hFi t).mono' (Real.continuous_exp.measurable.comp (measurable_const.mul hU)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun w => by rw [Real.norm_of_nonneg (Real.exp_nonneg _)]; exact hdom t w)
  refine ⟨hEi,fun t => ?_⟩
  unfold mgf
  have hI := integral_mono (hEi t) (hFi t) (hdom t)
  dsimp [F] at hI
  have hsub : Integrable (fun w => 2*Real.cosh (t*U w)-1) μ :=
    ((H t).1.const_mul 2).sub (integrable_const 1)
  rw [integral_add hsub (hUi.const_mul t),
    integral_sub ((H t).1.const_mul 2) (integrable_const 1),
    integral_const_mul,integral_const_mul,hmean,integral_const] at hI
  simp [Measure.real] at hI
  calc
    _ ≤ 2*(∫ w, Real.cosh (t*U w) ∂μ)-1 := hI
    _ ≤ 2*Real.exp (2*a^2*t^2)-1 := by linarith [(H t).2]
    _ ≤ Real.exp (4*a^2*t^2) := by
      rw [show 4*a^2*t^2 = 2*a^2*t^2+2*a^2*t^2 by ring,Real.exp_add]
      nlinarith [sq_nonneg (Real.exp (2*a^2*t^2)-1)]
    _ = _ := by congr 1; change _ = (8*a^2)*t^2/2; ring

#print axioms exp_le_two_cosh_sub_one_add
#print axioms even_factorial_bound
#print axioms cosh_of_even_moments
#print axioms subgaussian_of_even_moments
end
end APSS
