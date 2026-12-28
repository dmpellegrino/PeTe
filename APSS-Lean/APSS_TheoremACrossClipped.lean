import APSS_TheoremACrossRows
open Set MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal
namespace APSS
noncomputable section

/-- Specialization of the dimension-free row moment bound to the exact
manuscript clipped variables T_j=min(z_j²,1). -/
theorem cross_clipped_row_moment {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (z : ι → Ω → ℝ)
    (hm : ∀ j, Measurable (z j)) (hind : iIndepFun z μ)
    (hi : ∀ j, Integrable (fun ω => (z j ω)^2) μ)
    (hvar : (∑ j, ∫ ω, (z j ω)^2 ∂μ) ≤ 1)
    (u : ℝ) (hu : 0 < u) (k : ℕ) (hk : u ≤ k) :
    Integrable (fun ω => (1+∑ j, min ((z j ω)^2) 1)^u) μ ∧
      (∫ ω, (1+∑ j, min ((z j ω)^2) 1)^u ∂μ) ≤
        (k.factorial:ℝ)*Real.exp (Real.exp 1) := by
  let T : ι → Ω → ℝ := fun j ω => min ((z j ω)^2) 1
  have hTm (j : ι) : Measurable (T j) := ((hm j).pow_const 2).min measurable_const
  have hT (j : ι) (ω : Ω) : 0 ≤ T j ω := le_min (sq_nonneg _) zero_le_one
  have hT1 (j : ι) (ω : Ω) : T j ω ≤ 1 := min_le_right _ _
  have hindT : iIndepFun T μ :=
    hind.comp (fun _ x => min (x^2) 1) (fun _ => (measurable_id.pow_const 2).min measurable_const)
  have hI (j : ι) : Integrable (T j) μ :=
    (integrable_const (1:ℝ)).mono' (hTm j).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω => by rw [Real.norm_of_nonneg (hT j ω)]; exact hT1 j ω)
  have H : (∑ j, ∫ ω, T j ω ∂μ) ≤ 1 :=
    (Finset.sum_le_sum fun j _ => integral_mono_ae (hI j) (hi j)
      (Filter.Eventually.of_forall fun ω => min_le_left _ _)).trans hvar
  have HR := cross_row_moment μ T hTm hindT hT hT1 1 u H hu k hk
  simpa only [T,mul_one,show (1:ℝ)+(Real.exp 1-1)=Real.exp 1 by ring] using HR

#print axioms cross_clipped_row_moment
end
end APSS
