import APSS_SectionInfinityOneCriterion
import APSS_SectionCOneInfinity
import APSS_SectionQOneZeroOne
open Set Filter MeasureTheory ProbabilityTheory GaussianMeasure
open scoped BigOperators ENNReal
namespace APSS
noncomputable section
set_option maxHeartbeats 1500000

theorem sectionEntryMax_add_le {m n : ℕ} (A B : Fin m → Fin n → ℝ) :
    theoremBEntryMax (A+B) ≤ theoremBEntryMax A + theoremBEntryMax B := by
  unfold theoremBEntryMax
  apply absMaxOn_le _ _ (add_nonneg (absMaxOn_nonneg _ _) (absMaxOn_nonneg _ _))
  intro ij h
  have hA : |A ij.1 ij.2| ≤ absMaxOn Finset.univ (fun ij : Fin m × Fin n => A ij.1 ij.2) :=
    abs_le_absMaxOn Finset.univ (fun uv : Fin m × Fin n => A uv.1 uv.2) h
  have hB : |B ij.1 ij.2| ≤ absMaxOn Finset.univ (fun ij : Fin m × Fin n => B ij.1 ij.2) :=
    abs_le_absMaxOn Finset.univ (fun uv : Fin m × Fin n => B uv.1 uv.2) h
  change |A ij.1 ij.2 + B ij.1 ij.2| ≤ _
  exact (abs_add_le _ _).trans (add_le_add hA hB)

theorem sectionEntryMax_le_entrySum {m n : ℕ} (A : Fin m → Fin n → ℝ) :
    theoremBEntryMax A ≤ ∑ i, ∑ j, |A i j| := by
  unfold theoremBEntryMax
  apply absMaxOn_le _ _ (by positivity)
  intro ij _
  exact (Finset.single_le_sum (f := fun j => |A ij.1 j|) (fun _ _ => abs_nonneg _) (Finset.mem_univ ij.2)).trans
    (Finset.single_le_sum (f := fun i => ∑ j, |A i j|) (fun _ _ => by positivity) (Finset.mem_univ ij.1))

theorem cube_operator_add_le {m n : ℕ} (A B : Fin m → Fin n → ℝ) :
    matrixCubeOperator (A+B) ≤ matrixCubeOperator A + matrixCubeOperator B := by
  apply cube_operator_le_of_bilinear
  intro x y
  rw [massBilinear_add_matrix]
  exact (abs_add_le _ _).trans
    (add_le_add (cube_massBilinear_le A x y) (cube_massBilinear_le B x y))

theorem section_toInfinity_zero_one {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (M : ℕ → ℕ → Ω → ℝ)
    {p : ℝ} (hp : 1 ≤ p) (hm : ∀ i j, Measurable (M i j))
    (hind : iIndepFun (fun ij : ℕ×ℕ => M ij.1 ij.2) μ) :
    μ {ω | infiniteSectionNormToInfinity (fun i j => M i j ω) p = ⊤} = 0 ∨
    μ {ω | infiniteSectionNormToInfinity (fun i j => M i j ω) p = ⊤} = 1 := by
  rcases eq_or_lt_of_le hp with rfl | hp1
  · have H := generalSectionNorm_zero_one μ M (fun n => theoremBEntryMax (m:=n) (n:=n))
      sectionEntryMax_measurable (fun _ => sectionEntryMax_add_le) (fun _ => sectionEntryMax_le_entrySum) hm hind
    unfold infiniteSectionNormToInfinity
    simp_rw [matrixOneToInfinity_eq]
    exact H
  · simp_rw [infiniteSectionNormToInfinity_dual _ hp1]
    have hc : p.HolderConjugate (p/(p-1)) := (Real.holderConjugate_iff_eq_conjExponent hp1).2 rfl
    exact matrix_norm_zero_one μ (fun i j => M j i) (by norm_num) hc.symm
      (fun i j => hm j i) (hind.precomp (Equiv.prodComm ℕ ℕ).injective)

theorem section_fromInfinity_zero_one {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (M : ℕ → ℕ → Ω → ℝ)
    {q : ℝ} (hq : 1 ≤ q) (hm : ∀ i j, Measurable (M i j))
    (hind : iIndepFun (fun ij : ℕ×ℕ => M ij.1 ij.2) μ) :
    μ {ω | infiniteSectionNormFromInfinity (fun i j => M i j ω) q = ⊤} = 0 ∨
    μ {ω | infiniteSectionNormFromInfinity (fun i j => M i j ω) q = ⊤} = 1 := by
  rcases eq_or_lt_of_le hq with rfl | hq1
  · have H := generalSectionNorm_zero_one μ M (fun n => matrixCubeOperator (m:=n) (n:=n))
      (fun _ => matrixCubeOperator_continuous.measurable)
      (fun _ => cube_operator_add_le) (fun _ => matrixCubeOperator_le_entrySum) hm hind
    unfold infiniteSectionNormFromInfinity
    simp_rw [matrixFromInfinity_one_eq]
    exact H
  · simp_rw [infiniteSectionNormFromInfinity_dual _ hq1]
    have hc : q.HolderConjugate (q/(q-1)) := (Real.holderConjugate_iff_eq_conjExponent hq1).2 rfl
    exact qone_matrix_norm_zero_one μ (fun i j => M j i) hc.right_pos
      (fun i j => hm j i) (hind.precomp (Equiv.prodComm ℕ ℕ).injective)

theorem section_infinityInfinity_zero_one {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (M : ℕ → ℕ → Ω → ℝ)
    (hm : ∀ i j, Measurable (M i j))
    (hind : iIndepFun (fun ij : ℕ×ℕ => M ij.1 ij.2) μ) :
    μ {ω | infiniteSectionNormInfinityInfinity (fun i j => M i j ω) = ⊤} = 0 ∨
    μ {ω | infiniteSectionNormInfinityInfinity (fun i j => M i j ω) = ⊤} = 1 := by
  simp_rw [infiniteSectionNormInfinityInfinity_dual]
  exact qone_matrix_norm_zero_one μ (fun i j => M j i) (by norm_num)
    (fun i j => hm j i) (hind.precomp (Equiv.prodComm ℕ ℕ).injective)

#print axioms sectionEntryMax_add_le
#print axioms sectionEntryMax_le_entrySum
#print axioms cube_operator_add_le
#print axioms section_toInfinity_zero_one
#print axioms section_fromInfinity_zero_one
#print axioms section_infinityInfinity_zero_one
end
end APSS
