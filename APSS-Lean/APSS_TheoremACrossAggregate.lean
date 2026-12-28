import APSS_TheoremACrossHeavyIntegral

open Set MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal
namespace APSS
noncomputable section
set_option maxHeartbeats 1600000

theorem cross_lpNorm_power {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (f : Ω → ℝ) {r : ℝ} (hr : 0 < r) (hf : Measurable f) (h0 : ∀ ω, 0 ≤ f ω) :
    lpNorm f (ENNReal.ofReal r) μ = (∫ ω, (f ω)^r ∂μ)^(1/r) := by
  rw [lpNorm_eq_integral_norm_rpow_toReal (ENNReal.ofReal_ne_zero_iff.mpr hr)
    ENNReal.ofReal_ne_top hf.aestronglyMeasurable,ENNReal.toReal_ofReal hr.le]
  simp_rw [Real.norm_of_nonneg (h0 _),one_div]

/-- Aggregate the bounded-row contributions by concave Jensen at exponent r*b. -/
theorem cross_light_moment_aggregate {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (L : ι → ℝ) (H : ι → Ω → ℝ)
    {b r C : ℝ} (hb : 0 < b) (hr : 0 < r) (hrb : r*b ≤ 1) (hC : 0 ≤ C)
    (hL : ∀ i, 0 ≤ L i) (hH : ∀ i ω, 0 ≤ H i ω) (hm : ∀ i, Measurable (H i))
    (hi : ∀ i, Integrable (fun ω => (H i ω)^(1/(2*b))) μ)
    (hM : ∀ i, (∫ ω, (H i ω)^(1/(2*b)) ∂μ) ≤ C) :
    lpNorm (fun ω => (∑ i, (L i)^(1/b)*(H i ω)^(1/(2*b)))^b) (ENNReal.ofReal r) μ ≤
      C^b*(∑ i, (L i)^(1/b))^b := by
  let P := fun ω => ∑ i, (L i)^(1/b)*(H i ω)^(1/(2*b))
  have hP (ω : Ω) : 0 ≤ P ω := Finset.sum_nonneg fun i _ => mul_nonneg (Real.rpow_nonneg (hL i) _) (Real.rpow_nonneg (hH i ω) _)
  have hmP : Measurable P := Finset.measurable_sum _ fun i _ => measurable_const.mul ((hm i).pow_const _)
  have hPI : Integrable P μ := integrable_finsetSum _ fun i _ => (hi i).const_mul _
  have hv : 0 < r*b := mul_pos hr hb
  have hPI' : Integrable (fun ω => P ω^(r*b)) μ := by
    apply ((integrable_const (1:ℝ)).add hPI).mono' (hmP.pow_const _).aestronglyMeasurable
    apply Filter.Eventually.of_forall
    intro ω
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (hP ω) _)]
    change P ω^(r*b) ≤ 1+P ω
    by_cases h : P ω ≤ 1
    · exact (by simpa using Real.rpow_le_rpow (hP ω) h hv.le : P ω^(r*b) ≤ 1).trans (by linarith [hP ω])
    · have H' := Real.rpow_le_rpow_of_exponent_le (le_of_not_ge h) hrb
      rw [Real.rpow_one] at H'
      linarith
  have hPI'' : Integrable (fun ω => (P ω^(r*b))^(1/(r*b))) μ := by
    simp_rw [← Real.rpow_mul (hP _),mul_one_div_cancel hv.ne',Real.rpow_one]
    exact hPI
  have HJ := first_le_power_moment μ (fun ω => P ω^(r*b)) (1/(r*b))
    ((le_div_iff₀ hv).2 (by simpa using hrb)) (Filter.Eventually.of_forall fun ω => Real.rpow_nonneg (hP ω) _) hPI' hPI''
  simp_rw [← Real.rpow_mul (hP _),mul_one_div_cancel hv.ne',Real.rpow_one,one_div_div,div_one] at HJ
  have HS : (∫ ω, P ω ∂μ) ≤ C*(∑ i, (L i)^(1/b)) := by
    unfold P
    rw [integral_finsetSum _ (fun i _ => (hi i).const_mul _),Finset.mul_sum]
    simp_rw [integral_const_mul]
    apply Finset.sum_le_sum
    intro i _
    rw [mul_comm C]
    exact mul_le_mul_of_nonneg_left (hM i) (Real.rpow_nonneg (hL i) _)
  have hS : 0 ≤ ∑ i, (L i)^(1/b) := Finset.sum_nonneg fun i _ => Real.rpow_nonneg (hL i) _
  rw [show (fun ω => (∑ i, (L i)^(1/b)*(H i ω)^(1/(2*b)))^b) = fun ω => P ω^b from rfl,
    cross_lpNorm_power μ _ hr (hmP.pow_const _) (fun ω => Real.rpow_nonneg (hP ω) _)]
  simp_rw [← Real.rpow_mul (hP _), mul_comm b r]
  have HH := Real.rpow_le_rpow (integral_nonneg fun _ => Real.rpow_nonneg (hP _) _)
    (HJ.trans (Real.rpow_le_rpow (integral_nonneg hP) HS hv.le)) (by positivity : 0 ≤ 1/r)
  rw [← Real.rpow_mul (mul_nonneg hC hS),show r*b*(1/r)=b by field_simp,Real.mul_rpow hC hS] at HH
  exact HH

/-- Minkowski aggregation of row lengths at the exact exponents r≥u>0. -/
theorem cross_heavy_moment_aggregate {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    (μ : Measure Ω) (U : ι → Ω → ℝ) (R : ι → ℝ)
    {u r K : ℝ} (hu : 0 < u) (hur : u ≤ r) (hK : 0 ≤ K)
    (hU : ∀ i ω, 0 ≤ U i ω) (hR : ∀ i, 0 ≤ R i)
    (hm : ∀ i, Measurable (U i))
    (hi : ∀ i, Integrable (fun ω => (U i ω)^r) μ)
    (hM : ∀ i, (∫ ω, (U i ω)^r ∂μ) ≤ (K*R i)^r) :
    lpNorm (fun ω => (∑ i, (U i ω)^u)^(1/u)) (ENNReal.ofReal r) μ ≤
      K*(∑ i, (R i)^u)^(1/u) := by
  have hr := hu.trans_le hur
  let f : ι → Ω → ℝ := fun i ω => (U i ω)^u
  have hf (i : ι) (ω : Ω) : 0 ≤ f i ω := Real.rpow_nonneg (hU i ω) _
  have hfm (i : ι) : Measurable (f i) := (hm i).pow_const _
  have hfi (i : ι) : Integrable (fun ω => (f i ω)^(r/u)) μ := by
    simp_rw [f,← Real.rpow_mul (hU _ _),show u*(r/u)=r by field_simp]
    exact hi i
  have hfLp (i : ι) : MemLp (f i) (ENNReal.ofReal (r/u)) μ :=
    memLp_of_nonneg_power_integrable μ _ _ (by positivity) (hfm i) (hf i) (hfi i)
  have hP (ω : Ω) : 0 ≤ ∑ i, f i ω := Finset.sum_nonneg fun i _ => hf i ω
  have hPm : Measurable (fun ω => ∑ i, f i ω) := Finset.measurable_sum _ fun i _ => hfm i
  have hnorm : lpNorm (fun ω => ∑ i, f i ω) (ENNReal.ofReal (r/u)) μ ≤
      ∑ i, lpNorm (f i) (ENNReal.ofReal (r/u)) μ := by
    rw [show (fun ω => ∑ i, f i ω) = (∑ i, f i) by funext ω; simp]
    exact lpNorm_sum_le (s := Finset.univ)
      (f := f) (fun i _ => hfLp i) (by
        rw [← ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal ((le_div_iff₀ hu).2 (by simpa using hur)))
  have hM' (i : ι) : lpNorm (f i) (ENNReal.ofReal (r/u)) μ ≤ (K*R i)^u := by
    rw [cross_lpNorm_power μ _ (by positivity) (hfm i) (hf i)]
    simp_rw [f,← Real.rpow_mul (hU _ _),show u*(r/u)=r by field_simp]
    have HH := Real.rpow_le_rpow (integral_nonneg fun _ => Real.rpow_nonneg (hU i _) _) (hM i)
      (by positivity : 0 ≤ 1/(r/u))
    rw [← Real.rpow_mul (mul_nonneg hK (hR i)),show r*(1/(r/u))=u by field_simp] at HH
    exact HH
  have HS := hnorm.trans (Finset.sum_le_sum fun i _ => hM' i)
  rw [cross_lpNorm_power μ _ (by positivity) hPm hP] at HS
  have HE := Real.rpow_le_rpow (Real.rpow_nonneg (integral_nonneg fun _ => Real.rpow_nonneg (hP _) _) _) HS (by positivity : 0 ≤ 1/u)
  rw [← Real.rpow_mul (integral_nonneg fun _ => Real.rpow_nonneg (hP _) _),
    show (1/(r/u))*(1/u)=1/r by field_simp] at HE
  simp_rw [Real.mul_rpow hK (hR _),← Finset.mul_sum] at HE
  rw [Real.mul_rpow (Real.rpow_nonneg hK _) (Finset.sum_nonneg fun i _ => Real.rpow_nonneg (hR i) _),
    ← Real.rpow_mul hK,mul_one_div_cancel hu.ne',Real.rpow_one] at HE
  rw [cross_lpNorm_power μ _ hr (hPm.pow_const _) (fun ω => Real.rpow_nonneg (hP ω) _)]
  simp_rw [← Real.rpow_mul (hP _),show 1/u*r=r/u by ring]
  exact HE

#print axioms cross_lpNorm_power
#print axioms cross_light_moment_aggregate
#print axioms cross_heavy_moment_aggregate
end
end APSS
