import APSS_TheoremAMomentAssembly

open Set MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal
namespace APSS
noncomputable section
set_option maxHeartbeats 1600000

/-- In the range 1<q<p≤2, the reciprocal gap is at least two and the
positive factor requires exactly the moment exponent of Theorem A. -/
theorem theoremA_small_p_exponents {p q : ℝ} (hq : 1 < q) (hqp : q < p) (hp2 : p ≤ 2) :
    2 < q/(q-1) ∧ p/(p-1) < q/(q-1) ∧ 1 ≤ (p/(p-1))/2 ∧
    (absorptionExponent p q/2).HolderTriple ((q/(q-1))/2) ((p/(p-1))/2) := by
  have hp1 := hq.trans hqp
  have hp0 : 0 < p := by linarith
  have hq0 : 0 < q := by linarith
  have hp' : 0 < p-1 := by linarith
  have hq' : 0 < q-1 := by linarith
  have ht : 2 < q/(q-1) := (lt_div_iff₀ hq').2 (by linarith)
  have hst : p/(p-1) < q/(q-1) := (div_lt_div_iff₀ hp' hq').2 (by nlinarith)
  have hs : 2 ≤ p/(p-1) := (le_div_iff₀ hp').2 (by linarith)
  have hg : 0 < 1/q-1/p := sub_pos.mpr (div_lt_div_of_pos_left zero_lt_one hq0 hqp)
  have hg2 : 1/q-1/p ≤ 1/2 := by
    have H1 : 1/q ≤ 1 := (div_le_iff₀ hq0).2 (by linarith)
    have H2 : 1/2 ≤ 1/p := (le_div_iff₀ hp0).2 (by linarith)
    linarith
  have hr2 : 2 ≤ (1/q-1/p)⁻¹ := by
    rw [← one_div]
    exact (le_div_iff₀ hg).2 (by linarith)
  have hr : absorptionExponent p q = (1/q-1/p)⁻¹ := max_eq_right hr2
  refine ⟨ht,hst,by linarith,⟨?_,?_,by positivity⟩⟩
  · rw [hr]
    field_simp
    <;> ring
  · rw [hr]
    positivity

/-- The second-moment hypothesis in absorption is implied by the r-th
absolute-moment bound, since the underlying measure is a probability. -/
theorem theoremA_variance_from_moment {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (f : Ω → ℝ) {r K : ℝ}
    (hr : 2 ≤ r) (hK : 0 ≤ K) (hm : Measurable f)
    (hi : Integrable (fun ω => |f ω|^r) μ)
    (hZ : (∫ ω, |f ω|^r ∂μ) ≤ K^r) :
    (∫ ω, (f ω)^2 ∂μ) ≤ K^2 := by
  have hr0 : 0 < r := by linarith
  have hf := memLp_from_abs_moment μ f hr0 hm hi
  have hLp : lpNorm f (ENNReal.ofReal 2) μ ≤ lpNorm f (ENNReal.ofReal r) μ := by
    rw [← toReal_eLpNorm hf.aestronglyMeasurable,← toReal_eLpNorm hf.aestronglyMeasurable]
    exact ENNReal.toReal_mono hf.eLpNorm_ne_top
      (eLpNorm_le_eLpNorm_of_exponent_le (ENNReal.ofReal_le_ofReal hr) hf.aestronglyMeasurable)
  rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num : ENNReal.ofReal 2 ≠ 0)
    ENNReal.ofReal_ne_top hf.aestronglyMeasurable,
    lpNorm_eq_integral_norm_rpow_toReal (ENNReal.ofReal_ne_zero_iff.mpr hr0)
    ENNReal.ofReal_ne_top hf.aestronglyMeasurable,
    ENNReal.toReal_ofReal (by norm_num : (0:ℝ) ≤ 2),ENNReal.toReal_ofReal hr0.le] at hLp
  simp only [Real.norm_eq_abs,Real.rpow_two,sq_abs] at hLp
  have H := Real.rpow_le_rpow (integral_nonneg fun _ => Real.rpow_nonneg (abs_nonneg _) _)
    hZ (div_nonneg zero_le_one hr0.le)
  rw [← Real.rpow_mul hK,mul_one_div_cancel hr0.ne',Real.rpow_one] at H
  have H' : Real.sqrt (∫ ω, (f ω)^2 ∂μ) ≤ K := by
    rw [Real.sqrt_eq_rpow, one_div]
    exact hLp.trans (by simpa only [one_div] using H)
  have HH := pow_le_pow_left₀ (Real.sqrt_nonneg _) H' 2
  simpa only [Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)] using HH

/-- Theorem A in the range 1<q<p≤2, with the original independent centered
multiplier hypotheses and exact dimension-free moment exponent. -/
theorem theoremA_small_p {p q : ℝ} (hq : 1 < q) (hqp : q < p) (hp2 : p ≤ 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (m n : ℕ) [Nonempty (Fin m)] [Nonempty (Fin n)]
      (Ω : Type*) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (A : Fin m → Fin n → ℝ) (Z : Fin m → Fin n → Ω → ℝ) (K : ℝ),
    0 ≤ K →
    (∀ i j, Measurable (Z i j)) →
    iIndepFun (fun ij : Fin m × Fin n => Z ij.1 ij.2) μ →
    (∀ i j, Integrable (fun ω => |Z i j ω|^(absorptionExponent p q)) μ) →
    (∀ i j, (∫ ω, |Z i j ω|^(absorptionExponent p q) ∂μ) ≤ K^(absorptionExponent p q)) →
    (∀ i j, (∫ ω, Z i j ω ∂μ) = 0) →
    lpNorm (fun ω => matrixOperator p q (fun i j => A i j*Z i j ω)) (ENNReal.ofReal (absorptionExponent p q)) μ ≤
      C*K*(matrixDOne p q A+matrixDualSup (p/(p-1)) (q/(q-1)) A) := by
  obtain ⟨ht,hst,hc,hh⟩ := theoremA_small_p_exponents hq hqp hp2
  obtain ⟨C,hC,H⟩ := theoremA_finite_factor_assembly hq hqp (by linarith)
    ht hst hc le_rfl hh
  refine ⟨C,hC,?_⟩
  intro m n _ _ Ω _ μ _ A Z K hK hm hind hi hZ hcenter
  have hindA : iIndepFun (fun (ij : Fin m × Fin n) ω => A ij.1 ij.2*Z ij.1 ij.2 ω) μ :=
    hind.comp (fun ij x => A ij.1 ij.2*x) (fun ij => measurable_const.mul measurable_id)
  refine H m n Ω μ A Z K hK hm hindA hi hZ ?_ ?_
  · intro i j
    rw [integral_const_mul,hcenter i j,mul_zero]
  · intro i j
    have Hv := theoremA_variance_from_moment μ (Z i j) (le_max_left _ _) hK
      (hm i j) (hi i j) (hZ i j)
    simp_rw [mul_pow,integral_const_mul]
    calc
      _ ≤ (A i j)^2*K^2 := mul_le_mul_of_nonneg_left Hv (sq_nonneg _)
      _ = _ := mul_comm _ _

#print axioms theoremA_small_p_exponents
#print axioms theoremA_variance_from_moment
#print axioms theoremA_small_p
end
end APSS
