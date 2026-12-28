import APSS_EndpointGaussianCriterion
import APSS_SectionInfinityNorms
import APSS_SectionCrossingCriterion
open Set Filter MeasureTheory ProbabilityTheory GaussianMeasure
open scoped BigOperators ENNReal NNReal
namespace APSS
noncomputable section
set_option maxHeartbeats 1500000

theorem sectionEntryGaussian_mean_lipschitz {m n : ℕ} (A : Fin m → Fin n → ℝ)
    (M : ℝ) (hM : 0 < M) (hm : theoremBEntryMean A ≤ M) :
    ∃ h : 0 ≤ M/gaussianMomentFactor 1,
      LipschitzWith ⟨M/gaussianMomentFactor 1,h⟩
        (fun z => theoremBEntryMax (gaussianMatrix A z)) := by
  refine ⟨div_nonneg hM.le sectionGaussian_absMean_pos.le, LipschitzWith.of_dist_le_mul ?_⟩
  intro x y
  rw [Real.dist_eq,dist_eq_norm]
  change |theoremBEntryMax (gaussianMatrix A x)-theoremBEntryMax (gaussianMatrix A y)| ≤
    M/gaussianMomentFactor 1*‖x-y‖
  unfold theoremBEntryMax
  refine (absMaxOn_sub_le Finset.univ _ _).trans ?_
  apply absMaxOn_le _ _ (mul_nonneg (div_nonneg hM.le sectionGaussian_absMean_pos.le) (norm_nonneg _))
  intro ij _
  have hA : |A ij.1 ij.2| ≤ M/gaussianMomentFactor 1 := by
    apply (le_div_iff₀ sectionGaussian_absMean_pos).mpr
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_left (abs_le_absMaxOn Finset.univ
      (fun ij : Fin m × Fin n => A ij.1 ij.2) (Finset.mem_univ ij))
      sectionGaussian_absMean_pos.le).trans ((theoremB_entry_deterministic_lower A).trans hm)
  have hd : |x (finProdFinEquiv ij)-y (finProdFinEquiv ij)| ≤ ‖x-y‖ := by
    exact PiLp.norm_apply_le (x-y) (finProdFinEquiv ij)
  change |A ij.1 ij.2*x (finProdFinEquiv ij)-A ij.1 ij.2*y (finProdFinEquiv ij)| ≤ _
  rw [← mul_sub,abs_mul]
  exact mul_le_mul hA hd (abs_nonneg _) (div_nonneg hM.le sectionGaussian_absMean_pos.le)

theorem sectionEntryMax_measurable (n : ℕ) : Measurable (theoremBEntryMax (m := n) (n := n)) := by
  unfold theoremBEntryMax
  exact measurable_absMaxOn (Finset.univ : Finset (Fin n × Fin n))
    (fun ij (B : Fin n → Fin n → ℝ) => B ij.1 ij.2)
    (fun ij _ => (measurable_pi_apply ij.2).comp (measurable_pi_apply ij.1))

theorem sectionEntryMax_zero_dim (B : Fin 0 → Fin 0 → ℝ) : theoremBEntryMax B = 0 := by
  unfold theoremBEntryMax
  rw [show (Finset.univ : Finset (Fin 0 × Fin 0)) = ∅ by ext x; exact Fin.elim0 x.1]
  exact absMaxOn_empty _

theorem sectionEntryMax_monotone (A : ℕ → ℕ → ℝ) (n k : ℕ) (h : n ≤ k) :
    theoremBEntryMax (fun (i j : Fin n) => A i j) ≤
      theoremBEntryMax (fun (i j : Fin k) => A i j) := by
  apply (ENNReal.ofReal_le_ofReal_iff (absMaxOn_nonneg _ _)).mp
  exact (sectionEntrySup_eq_entryMax_infty A n).symm.le.trans
    ((sectionEntrySup_mono A h).trans (sectionEntrySup_eq_entryMax_infty A k).le)

theorem theoremC_oneInfinity_mean_iff {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (A : ℕ → ℕ → ℝ)
    (g : ℕ → ℕ → Ω → ℝ) (hg : ∀ i j, Measurable (g i j))
    (hind : iIndepFun (fun ij : ℕ×ℕ => g ij.1 ij.2) μ)
    (hlaw : ∀ i j, μ.map (g i j) = gaussianReal 0 1) :
    (∀ᵐ ω ∂μ, infiniteSectionNormToInfinity (fun i j => A i j*g i j ω) 1 < ⊤) ↔
      ∃ C : ℝ, 0 ≤ C ∧ ∀ n, theoremBEntryMean (fun (i j : Fin n) => A i j) ≤ C := by
  have H := sectionGaussian_general_mean_iff μ A g hg hind hlaw
    (fun n => theoremBEntryMax (m := n) (n := n)) sectionEntryMax_measurable
    (fun n B => absMaxOn_nonneg _ _) sectionEntryMax_monotone sectionEntryMax_zero_dim
    (fun n => theoremB_entryMax_integrable _) (fun n M hM hm => sectionEntryGaussian_mean_lipschitz _ M hM hm)
  have E (B : ℕ → ℕ → ℝ) :
      generalSectionNorm (fun n => theoremBEntryMax (m := n) (n := n)) B =
      infiniteSectionNormToInfinity B 1 := by
    unfold generalSectionNorm infiniteSectionNormToInfinity
    apply iSup_congr
    intro n
    rw [matrixOneToInfinity_eq]
  simpa only [E,theoremBEntryMean] using H

theorem theoremC_oneInfinity_iff {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (A : ℕ → ℕ → ℝ)
    (g : ℕ → ℕ → Ω → ℝ) (hg : ∀ i j, Measurable (g i j))
    (hind : iIndepFun (fun ij : ℕ×ℕ => g ij.1 ij.2) μ)
    (hlaw : ∀ i j, μ.map (g i j) = gaussianReal 0 1) :
    (∀ᵐ ω ∂μ, infiniteSectionNormToInfinity (fun i j => A i j*g i j ω) 1 < ⊤) ↔
      (∫⁻ ω, (⨆ i : ℕ, ⨆ j : ℕ, ENNReal.ofReal |A i j*g i j ω|) ∂μ) < ⊤ := by
  rw [theoremC_oneInfinity_mean_iff μ A g hg hind hlaw,← sectionGaussian_entryMean_iSup μ A g hg hind hlaw]
  constructor
  · rintro ⟨C,hC,h⟩
    exact (iSup_le fun n => ENNReal.ofReal_le_ofReal (h n)).trans_lt ENNReal.ofReal_lt_top
  · intro h
    refine ⟨(⨆ N : ℕ, ENNReal.ofReal (theoremBEntryMean (fun (i j : Fin N) => A i j))).toReal, ENNReal.toReal_nonneg,fun n => (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp ?_⟩
    rw [ENNReal.ofReal_toReal h.ne]
    exact le_iSup (fun n => ENNReal.ofReal (theoremBEntryMean (fun (i j : Fin n) => A i j))) n

#print axioms sectionEntryGaussian_mean_lipschitz
#print axioms sectionEntryMax_measurable
#print axioms sectionEntryMax_zero_dim
#print axioms sectionEntryMax_monotone
#print axioms theoremC_oneInfinity_mean_iff
#print axioms theoremC_oneInfinity_iff
end
end APSS
