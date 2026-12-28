import APSS_SectionGaussianSufficiency

open Set MeasureTheory ProbabilityTheory GaussianMeasure
open scoped BigOperators ENNReal NNReal
namespace APSS
noncomputable section
set_option maxHeartbeats 1500000

/-- Infinite square-matrix condition directly bounds the square-function
quantity on every finite section. -/
theorem sectionSquare_bound {p q D : ℝ} (hp : 0 < p) (hq : 0 < q)
    (A : ℕ → ℕ → ℝ) (hD : 0 ≤ D)
    (h : infiniteSectionNorm (fun i j => (A i j)^2) (p/2) (q/2) ≤ ENNReal.ofReal (D^2))
    (N : ℕ) : gridSquareFunctionSup p q (fun (i j : Fin N) => A i j) ≤ D := by
  rw [← section_squareFunction_eq A hp hq] at h
  have H := (le_iSup (fun N : ℕ => ENNReal.ofReal
    (gridSquareFunctionSup p q (fun (i j : Fin N) => A i j)^2)) N).trans h
  have H' := (ENNReal.ofReal_le_ofReal_iff (sq_nonneg D)).mp H
  exact (sq_le_sq₀ (gridSquareFunctionSup_nonneg _ hp hq) hD).mp H'

/-- Theorem C's sufficient implication in the finite subquadratic regime:
finiteness of the two squared-matrix norms and the full ranked-column
functional implies almost sure boundedness of the infinite Gaussian matrix. -/
theorem sectionRanked_subquadratic_sufficient {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (A : ℕ → ℕ → ℝ) (g : ℕ → ℕ → Ω → ℝ) (hg : ∀ i j, Measurable (g i j))
    (hind : iIndepFun (fun ij : ℕ×ℕ => g ij.1 ij.2) μ)
    (hlaw : ∀ i j, μ.map (g i j) = gaussianReal 0 1)
    {p q : ℝ} (hp : 1 < p) (hpq : p ≤ q) (hq2 : q < 2)
    (hD1 : infiniteSectionNorm (fun i j => (A i j)^2) (p/2) (q/2) < ⊤)
    (hD2 : infiniteSectionNorm (fun j i => (A i j)^2) ((q/(q-1))/2) ((p/(p-1))/2) < ⊤)
    (hL : infiniteRankedColumnValue A (2*q/(2-q)) < ⊤) :
    ∀ᵐ ω ∂μ, ∃ S : ℝ, 0 ≤ S ∧ infiniteMatrixBound (fun i j => A i j*g i j ω) p q S := by
  let D₁ := Real.sqrt (infiniteSectionNorm (fun i j => (A i j)^2) (p/2) (q/2)).toReal
  let D₂ := Real.sqrt (infiniteSectionNorm (fun j i => (A i j)^2) ((q/(q-1))/2) ((p/(p-1))/2)).toReal
  let L := (infiniteRankedColumnValue A (2*q/(2-q))).toReal
  let C := rankedGaussianC*((p/(p-1))^(1/2+1/q)/(1-q/2))
  have hp0 : 0 < p := by linarith
  have hq := hp.trans_le hpq
  have hq0 : 0 < q := by linarith
  have hqv : q.HolderConjugate (q/(q-1)) := (Real.holderConjugate_iff_eq_conjExponent hq).2 rfl
  have hpt : p.HolderConjugate (p/(p-1)) := (Real.holderConjugate_iff_eq_conjExponent hp).2 rfl
  have hs : 0 < 2*q/(2-q) := by positivity
  have HD1 (N : ℕ) : gridSquareFunctionSup p q (fun (i j : Fin N) => A i j) ≤ D₁ := by
    apply sectionSquare_bound hp0 hq0 A (Real.sqrt_nonneg _)
    rw [Real.sq_sqrt ENNReal.toReal_nonneg,ENNReal.ofReal_toReal hD1.ne]
  have HD2 (N : ℕ) : gridSquareFunctionSup (q/(q-1)) (p/(p-1)) (fun (j i : Fin N) => A i j) ≤ D₂ := by
    apply sectionSquare_bound hqv.symm.left_pos hpt.symm.left_pos (fun j i => A i j) (Real.sqrt_nonneg _)
    rw [Real.sq_sqrt ENNReal.toReal_nonneg,ENNReal.ofReal_toReal hD2.ne]
  have HL (N : ℕ) : rankedColumnNorm (2*q/(2-q)) (fun (i j : Fin N) => A i j) ≤ L := by
    have H := le_iSup (fun N : ℕ => ENNReal.ofReal (weakRankValue (fun j : Fin N => sectionColumnNorm A (2*q/(2-q)) N j))) N
    rw [infiniteRankedColumnValue_eq_sections A hs,← ENNReal.ofReal_toReal hL.ne] at H
    exact (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp H
  have hC : 0 ≤ C := by
    have H0 : 0 ≤ rankedGaussianC := by
      unfold rankedGaussianC
      positivity [rankedGaussianK_pos,gaussianUniformConstant_nonneg]
    exact mul_nonneg H0 (div_nonneg (Real.rpow_nonneg hpt.symm.left_pos.le _) (by linarith))
  apply (sectionGaussian_sufficient μ A g hg hind hlaw hp0 hq.le (C := C*(D₁+D₂+L)) ?_).2
  intro N
  by_cases hN : N = 0
  · subst N
    have E (z : GSpace (0*0)) : (gaussianMatrix (fun (i j : Fin 0) => A i j) z) = 0 := by
      funext i; exact Fin.elim0 i
    simp_rw [E,matrixOperator_zero hp0 hqv,integral_zero]
    exact mul_nonneg hC (add_nonneg (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) ENNReal.toReal_nonneg)
  · have H := rankedGaussian_homogeneous (Nat.mul_pos (Nat.pos_of_ne_zero hN) (Nat.pos_of_ne_zero hN))
      (fun (i j : Fin N) => A i j) hp hpq hq2
    exact H.trans (mul_le_mul_of_nonneg_left (add_le_add (add_le_add (HD1 N) (HD2 N)) (HL N)) hC)

#print axioms sectionSquare_bound
#print axioms sectionRanked_subquadratic_sufficient
end
end APSS
