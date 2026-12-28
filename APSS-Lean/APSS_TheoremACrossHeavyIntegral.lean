import APSS_TheoremACrossHeavyMoments

open Set MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal
namespace APSS
noncomputable section
set_option maxHeartbeats 1600000

/-- Leave-one-out independence for measurable functions of independent
coordinates. The same underlying coordinate generates both W and T. -/
theorem cross_leave_one_out_independent {Ω ι : Type*} [MeasurableSpace Ω]
    [Fintype ι] [DecidableEq ι] (μ : Measure Ω) (z : ι → Ω → ℝ)
    (hm : ∀ j, Measurable (z j)) (hind : iIndepFun z μ)
    (w t : ι → ℝ → ℝ) (hw : ∀ j, Measurable (w j)) (ht : ∀ j, Measurable (t j))
    (j : ι) (r d : ℝ) :
    IndepFun (fun ω => |w j (z j ω)|^r)
      (fun ω => (1+∑ k ∈ Finset.univ.erase j, t k (z k ω))^d) μ := by
  let S : Finset ι := {j}
  let U : Finset ι := Finset.univ.erase j
  have hdis : Disjoint S U := Finset.disjoint_singleton_left.mpr (Finset.notMem_erase j _)
  let j' : S := ⟨j,by simp [S]⟩
  let f : (S → ℝ) → ℝ := fun a => |w j (a j')|^r
  let g : (U → ℝ) → ℝ := fun a => (1+∑ k : U, t k (a k))^d
  have hf : Measurable f := (continuous_abs.measurable.comp ((hw j).comp (measurable_pi_apply j'))).pow_const r
  have hGsum : Measurable (fun a : U → ℝ => ∑ k : U, t k (a k)) :=
    Finset.measurable_sum _ fun k _ => (ht k).comp (measurable_pi_apply k)
  have hg : Measurable g := (measurable_const.add hGsum).pow_const d
  have H := (hind.indepFun_finset S U hdis hm).comp hf hg
  have hsum (ω : Ω) : (∑ k : U, t k (z k ω)) = ∑ k ∈ Finset.univ.erase j, t k (z k ω) := by
    exact Finset.sum_attach U (fun k => t k (z k ω))
  simpa only [Function.comp_def,f,g,j',hsum] using H

/-- The row moment bound for the heavy part, once the scalar moments and
leave-one-out moment estimates are known. -/
theorem cross_heavy_integral {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] [DecidableEq ι]
    (μ : Measure Ω) (W T : ι → Ω → ℝ)
    {s r C : ℝ} (hs : 0 < s) (hsr : s < r) (hC : 0 ≤ C)
    (hm : ∀ j, Measurable (W j))
    (hT : ∀ j ω, 0 ≤ T j ω) (hheavy : ∀ j ω, W j ω ≠ 0 → T j ω=1)
    (hi : ∀ j, Integrable (fun ω => |W j ω|^r) μ)
    (hJ : ∀ j, Integrable (fun ω => (1+∑ k ∈ Finset.univ.erase j, T k ω)^(r/s-1)) μ)
    (hM : ∀ j, (∫ ω, (1+∑ k ∈ Finset.univ.erase j, T k ω)^(r/s-1) ∂μ) ≤ C)
    (hind : ∀ j, IndepFun (fun ω => |W j ω|^r)
      (fun ω => (1+∑ k ∈ Finset.univ.erase j, T k ω)^(r/s-1)) μ) :
    Integrable (fun ω => (∑ j, |W j ω|^s)^(r/s)) μ ∧
      (∫ ω, (∑ j, |W j ω|^s)^(r/s) ∂μ) ≤ C * ∑ j, ∫ ω, |W j ω|^r ∂μ := by
  let G : ι → Ω → ℝ := fun j ω => |W j ω|^r * (1+∑ k ∈ Finset.univ.erase j, T k ω)^(r/s-1)
  have hGi (j : ι) : Integrable (G j) μ := (hind j).integrable_mul (hi j) (hJ j)
  have hsum : Integrable (fun ω => ∑ j, G j ω) μ :=
    integrable_finsetSum _ (fun j _ => hGi j)
  have hU : Measurable (fun ω => (∑ j, |W j ω|^s)^(r/s)) :=
    (Finset.measurable_sum _ (fun j _ => (continuous_abs.measurable.comp (hm j)).pow_const s)).pow_const _
  have hpoint (ω : Ω) : (∑ j, |W j ω|^s)^(r/s) ≤ ∑ j, G j ω :=
    cross_heavy_leave_one_out (fun j => W j ω) (fun j => T j ω) (fun j => hT j ω) (fun j => hheavy j ω) hs hsr
  have hI := hsum.mono' hU.aestronglyMeasurable
    (Filter.Eventually.of_forall fun ω => by rw [Real.norm_of_nonneg (by positivity)]; exact hpoint ω)
  refine ⟨hI,?_⟩
  have HH := integral_mono_ae hI hsum (Filter.Eventually.of_forall hpoint)
  rw [integral_finsetSum _ (fun j _ => hGi j)] at HH
  refine HH.trans ?_
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  change (∫ ω, |W j ω|^r * (1+∑ k ∈ Finset.univ.erase j, T k ω)^(r/s-1) ∂μ) ≤ _
  rw [(hind j).integral_fun_mul_eq_mul_integral (hi j).aestronglyMeasurable (hJ j).aestronglyMeasurable,mul_comm C]
  exact mul_le_mul_of_nonneg_left (hM j) (integral_nonneg fun ω => Real.rpow_nonneg (abs_nonneg _) _)

#print axioms cross_leave_one_out_independent
#print axioms cross_heavy_integral
end
end APSS
