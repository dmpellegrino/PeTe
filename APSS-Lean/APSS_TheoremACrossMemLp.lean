import APSS_TheoremACrossNormalizedHeavy

open Set MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal
namespace APSS
noncomputable section
set_option maxHeartbeats 1600000

theorem cross_integrable_small_power {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (f : Ω → ℝ)
    {v : ℝ} (hv : 0 < v) (hv1 : v ≤ 1)
    (hf : Measurable f) (h0 : ∀ ω, 0 ≤ f ω) (hi : Integrable f μ) :
    Integrable (fun ω => (f ω)^v) μ := by
  apply ((integrable_const (1:ℝ)).add hi).mono' (hf.pow_const _).aestronglyMeasurable
  apply Filter.Eventually.of_forall
  intro ω
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (h0 ω) _)]
  change f ω^v ≤ 1+f ω
  by_cases h : f ω ≤ 1
  · exact (by simpa using Real.rpow_le_rpow (h0 ω) h hv.le : f ω^v ≤ 1).trans (by linarith [h0 ω])
  · have H := Real.rpow_le_rpow_of_exponent_le (le_of_not_ge h) hv1
    rw [Real.rpow_one] at H
    linarith

theorem cross_light_aggregate_memLp {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (L : ι → ℝ) (H : ι → Ω → ℝ)
    {b r : ℝ} (hb : 0 < b) (hr : 0 < r) (hrb : r*b ≤ 1)
    (hL : ∀ i, 0 ≤ L i) (hH : ∀ i ω, 0 ≤ H i ω)
    (hm : ∀ i, Measurable (H i))
    (hi : ∀ i, Integrable (fun ω => (H i ω)^(1/(2*b))) μ) :
    MemLp (fun ω => (∑ i, (L i)^(1/b)*(H i ω)^(1/(2*b)))^b) (ENNReal.ofReal r) μ := by
  let P := fun ω => ∑ i, (L i)^(1/b)*(H i ω)^(1/(2*b))
  have hP (ω : Ω) : 0 ≤ P ω := Finset.sum_nonneg fun i _ => mul_nonneg (Real.rpow_nonneg (hL i) _) (Real.rpow_nonneg (hH i ω) _)
  have hmP : Measurable P := Finset.measurable_sum _ fun i _ => measurable_const.mul ((hm i).pow_const _)
  have hPI : Integrable P μ := integrable_finsetSum _ fun i _ => (hi i).const_mul _
  apply memLp_of_nonneg_power_integrable μ _ r hr (hmP.pow_const _) (fun ω => Real.rpow_nonneg (hP ω) _)
  change Integrable (fun ω => (P ω^b)^r) μ
  simp_rw [← Real.rpow_mul (hP _),mul_comm b r]
  exact cross_integrable_small_power μ P (mul_pos hr hb) hrb hmP hP hPI

theorem cross_heavy_aggregate_memLp {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    (μ : Measure Ω) (U : ι → Ω → ℝ) {u r : ℝ} (hu : 0 < u) (hur : u ≤ r)
    (hU : ∀ i ω, 0 ≤ U i ω) (hm : ∀ i, Measurable (U i))
    (hi : ∀ i, Integrable (fun ω => (U i ω)^r) μ) :
    MemLp (fun ω => (∑ i, (U i ω)^u)^(1/u)) (ENNReal.ofReal r) μ := by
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
  have hLp : MemLp (fun ω => ∑ i, f i ω) (ENNReal.ofReal (r/u)) μ := by
    rw [show (fun ω => ∑ i, f i ω) = (∑ i, f i) by funext ω; simp]
    exact memLp_finsetSum' Finset.univ (fun i _ => hfLp i)
  have hI := hLp.integrable_norm_rpow (ENNReal.ofReal_ne_zero_iff.mpr (by positivity)) ENNReal.ofReal_ne_top
  simp_rw [Real.norm_of_nonneg (hP _),ENNReal.toReal_ofReal (by positivity : 0 ≤ r/u)] at hI
  apply memLp_of_nonneg_power_integrable μ _ r hr (hPm.pow_const _) (fun ω => Real.rpow_nonneg (hP ω) _)
  change Integrable (fun ω => ((∑ i, f i ω)^(1/u))^r) μ
  simp_rw [← Real.rpow_mul (hP _),show 1/u*r=r/u by ring]
  exact hI

/-- Exact clipped row H moment, without the harmless plus one. -/
theorem cross_clipped_row_H_moment {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (z : ι → Ω → ℝ)
    (hm : ∀ j, Measurable (z j)) (hind : iIndepFun z μ)
    (hi : ∀ j, Integrable (fun ω => (z j ω)^2) μ)
    (hvar : (∑ j, ∫ ω, (z j ω)^2 ∂μ) ≤ 1)
    {u : ℝ} (hu : 0 < u) (k : ℕ) (hk : u ≤ k) :
    Integrable (fun ω => (∑ j, min ((z j ω)^2) 1)^u) μ ∧
      (∫ ω, (∑ j, min ((z j ω)^2) 1)^u ∂μ) ≤
        (k.factorial:ℝ)*Real.exp (Real.exp 1) := by
  let H := fun ω => ∑ j, min ((z j ω)^2) 1
  have hH (ω : Ω) : 0 ≤ H ω := Finset.sum_nonneg fun j _ => le_min (sq_nonneg _) zero_le_one
  have hmH : Measurable H := Finset.measurable_sum _ fun j _ => ((hm j).pow_const 2).min measurable_const
  obtain ⟨hI,hB⟩ := cross_clipped_row_moment μ z hm hind hi hvar u hu k hk
  have hP (ω : Ω) : H ω^u ≤ (1+H ω)^u :=
    Real.rpow_le_rpow (hH ω) (by linarith) hu.le
  have hI' := hI.mono' (hmH.pow_const u).aestronglyMeasurable
    (Filter.Eventually.of_forall fun ω => by rw [Real.norm_of_nonneg (Real.rpow_nonneg (hH ω) _)]; exact hP ω)
  exact ⟨hI', (integral_mono_ae hI' hI (Filter.Eventually.of_forall hP)).trans hB⟩

#print axioms cross_integrable_small_power
#print axioms cross_light_aggregate_memLp
#print axioms cross_heavy_aggregate_memLp
#print axioms cross_clipped_row_H_moment
end
end APSS
