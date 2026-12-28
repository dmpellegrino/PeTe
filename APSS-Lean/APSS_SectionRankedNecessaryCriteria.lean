import APSS_SectionGaussianNecessity
import APSS_TheoremBGaussianLower

open Set Filter MeasureTheory ProbabilityTheory GaussianMeasure
open scoped BigOperators ENNReal
namespace APSS
noncomputable section
set_option maxHeartbeats 1500000

/-- Uniform section square-function bounds imply finite squared-matrix norm. -/
theorem sectionSquare_finite_of_bound (A : ℕ → ℕ → ℝ) {p q D : ℝ}
    (hp : 0 < p) (hq : 0 < q) (hD : 0 ≤ D)
    (h : ∀ N, gridSquareFunctionSup p q (fun (i j : Fin N) => A i j) ≤ D) :
    infiniteSectionNorm (fun i j => (A i j)^2) (p/2) (q/2) < ⊤ := by
  rw [← section_squareFunction_eq A hp hq]
  apply lt_of_le_of_lt _ (ENNReal.ofReal_lt_top (r := D^2))
  exact iSup_le fun N => ENNReal.ofReal_le_ofReal
    (pow_le_pow_left₀ (gridSquareFunctionSup_nonneg _ hp hq) (h N) 2)

/-- Necessity of the two squared-matrix conditions of Theorem C. -/
theorem sectionGaussian_necessary_square {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (A : ℕ → ℕ → ℝ)
    (g : ℕ → ℕ → Ω → ℝ) (hg : ∀ i j, Measurable (g i j))
    (hind : iIndepFun (fun ij : ℕ×ℕ => g ij.1 ij.2) μ)
    (hlaw : ∀ i j, μ.map (g i j) = gaussianReal 0 1)
    {p q : ℝ} (hp : 1 < p) (hq : 1 < q)
    (hfin : ∀ᵐ ω ∂μ, infiniteSectionNorm (fun i j => A i j*g i j ω) p q < ⊤) :
    infiniteSectionNorm (fun i j => (A i j)^2) (p/2) (q/2) < ⊤ ∧
      infiniteSectionNorm (fun j i => (A i j)^2) ((q/(q-1))/2) ((p/(p-1))/2) < ⊤ := by
  have hpt : p.HolderConjugate (p/(p-1)) := (Real.holderConjugate_iff_eq_conjExponent hp).2 rfl
  have hqv : q.HolderConjugate (q/(q-1)) := (Real.holderConjugate_iff_eq_conjExponent hq).2 rfl
  obtain ⟨C,hC,hmean⟩ := sectionGaussian_necessary μ A g hg hind hlaw hpt.left_pos hqv hfin
  let D := 2*C/gaussianMomentFactor 1
  have hD : 0 ≤ D := div_nonneg (by positivity) sectionGaussian_absMean_pos.le
  have H (N : ℕ) := (theoremB_D1D2_lower (fun (i j : Fin N) => A i j) hp hq).trans
    (mul_le_mul_of_nonneg_left (hmean N) (by norm_num : (0:ℝ)≤2))
  have H' (N : ℕ) : gridSquareFunctionSup p q (fun (i j : Fin N) => A i j)+
    gridSquareFunctionSup (q/(q-1)) (p/(p-1)) (fun (j i : Fin N) => A i j) ≤ D :=
    (le_div_iff₀ sectionGaussian_absMean_pos).mpr (by rw [mul_comm]; exact H N)
  refine ⟨sectionSquare_finite_of_bound A hpt.left_pos hqv.left_pos hD (fun N => ?_),
    sectionSquare_finite_of_bound (fun j i => A i j) hqv.symm.left_pos hpt.symm.left_pos hD (fun N => ?_)⟩
  · exact (le_add_of_nonneg_right (gridSquareFunctionSup_nonneg _ hqv.symm.left_pos hpt.symm.left_pos)).trans (H' N)
  · exact (le_add_of_nonneg_left (gridSquareFunctionSup_nonneg _ hpt.left_pos hqv.left_pos)).trans (H' N)

/-- Uniform bounds on finite ranks control the full infinite rank functional. -/
theorem sectionRanked_finite_of_bound (A : ℕ → ℕ → ℝ) {s D : ℝ}
    (hs : 0 < s)
    (h : ∀ N, rankedColumnNorm s (fun (i j : Fin N) => A i j) ≤ D) :
    infiniteRankedColumnValue A s < ⊤ := by
  rw [← infiniteRankedColumnValue_eq_sections A hs]
  apply lt_of_le_of_lt _ (ENNReal.ofReal_lt_top (r := D))
  exact iSup_le fun N => ENNReal.ofReal_le_ofReal (h N)

/-- Necesity of the third infinite criterion, given the finite rank lower estimate. -/
theorem sectionGaussian_necessary_rank {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (A : ℕ → ℕ → ℝ)
    (g : ℕ → ℕ → Ω → ℝ) (hg : ∀ i j, Measurable (g i j))
    (hind : iIndepFun (fun ij : ℕ×ℕ => g ij.1 ij.2) μ)
    (hlaw : ∀ i j, μ.map (g i j) = gaussianReal 0 1)
    {p q v s κ : ℝ} (hp : 0 < p) (hqv : q.HolderConjugate v) (hs : 0 < s) (hκ : 0 ≤ κ)
    (hfin : ∀ᵐ ω ∂μ, infiniteSectionNorm (fun i j => A i j*g i j ω) p q < ⊤)
    (hlower : ∀ N : ℕ, rankedColumnNorm s (fun (i j : Fin N) => A i j) ≤
      κ*(∫ z, matrixOperator p q (gaussianMatrix (fun (i j : Fin N) => A i j) z) ∂stdGaussianE (N*N))) :
    infiniteRankedColumnValue A s < ⊤ := by
  obtain ⟨C,_,hmean⟩ := sectionGaussian_necessary μ A g hg hind hlaw hp hqv hfin
  exact sectionRanked_finite_of_bound A hs
    (fun N => (hlower N).trans (mul_le_mul_of_nonneg_left (hmean N) hκ))

#print axioms sectionSquare_finite_of_bound
#print axioms sectionGaussian_necessary_square
#print axioms sectionRanked_finite_of_bound
#print axioms sectionGaussian_necessary_rank
end
end APSS
