import APSS_SectionCManuscript
import APSS_TheoremBDualEndpoints
open Set Filter MeasureTheory ProbabilityTheory GaussianMeasure
open scoped BigOperators ENNReal Topology
namespace APSS
noncomputable section
set_option maxHeartbeats 1500000

/-- Endpoint p=1 below two: the first square function and logarithmic
column sequence exactly characterize almost-sure boundedness. -/
theorem theoremC_pone_subquadratic_iff {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (A : ℕ → ℕ → ℝ)
    (g : ℕ → ℕ → Ω → ℝ) (hg : ∀ i j, Measurable (g i j))
    (hind : iIndepFun (fun ij : ℕ×ℕ => g ij.1 ij.2) μ)
    (hlaw : ∀ i j, μ.map (g i j) = gaussianReal 0 1)
    {q : ℝ} (hq : 1 < q) (hq2 : q < 2) :
    (∀ᵐ ω ∂μ, infiniteSectionNorm (fun i j => A i j*g i j ω) 1 q < ⊤) ↔
    infiniteSectionNorm (fun i j => (A i j)^2) (1/2) (q/2) < ⊤ ∧
    infiniteRankedColumnValue A (2*q/(2-q)) < ⊤ := by
  have hp0 : 0 < (1:ℝ) := by norm_num
  have hq0 : 0 < q := by linarith
  have hs : 0 < 2*q/(2-q) := by positivity
  have hqv : q.HolderConjugate (q/(q-1)) := (Real.holderConjugate_iff_eq_conjExponent hq).2 rfl
  constructor
  · intro h
    obtain ⟨C,hC,hmean⟩ := sectionGaussian_necessary μ A g hg hind hlaw hp0 hqv h
    refine ⟨sectionSquare_finite_of_bound A hp0 hq0 (div_nonneg hC sectionGaussian_absMean_pos.le) (fun N => ?_),?_⟩
    · apply (le_div_iff₀ sectionGaussian_absMean_pos).mpr
      rw [mul_comm]
      exact (theoremB_D1_lower (fun (i j : Fin N) => A i j) hp0 hq.le).trans (hmean N)
    · apply sectionRanked_finite_of_bound A hs (D := C/gaussianMaxLowerConstant)
      intro N
      apply (le_div_iff₀ gaussianMaxLowerConstant_pos).mpr
      rw [mul_comm]
      exact (theoremB_L_lower (fun (i j : Fin N) => A i j) hp0 hq hq2).trans (hmean N)
  · rintro ⟨hD,hL⟩
    let D := Real.sqrt (infiniteSectionNorm (fun i j => (A i j)^2) (1/2) (q/2)).toReal
    let L := (infiniteRankedColumnValue A (2*q/(2-q))).toReal
    have hD0 (N : ℕ) : gridSquareFunctionSup 1 q (fun (i j : Fin N) => A i j) ≤ D := by
      apply sectionSquare_bound hp0 hq0 A (Real.sqrt_nonneg _)
      rw [Real.sq_sqrt ENNReal.toReal_nonneg,ENNReal.ofReal_toReal hD.ne]
    have hL0 (N : ℕ) : rankedColumnNorm (2*q/(2-q)) (fun (i j : Fin N) => A i j) ≤ L := by
      have H := le_iSup (fun N : ℕ => ENNReal.ofReal (weakRankValue (fun j : Fin N => sectionColumnNorm A (2*q/(2-q)) N j))) N
      rw [infiniteRankedColumnValue_eq_sections A hs,← ENNReal.ofReal_toReal hL.ne] at H
      exact (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp H
    have hmean (N : ℕ) : (∫ z, matrixOperator 1 q
      (gaussianMatrix (fun (i j : Fin N) => A i j) z) ∂stdGaussianE (N*N)) ≤ D+3*L := by
      by_cases hN : N=0
      · subst N
        have E (z : GSpace (0*0)) : gaussianMatrix (fun (i j : Fin 0) => A i j) z = 0 := by
          funext i; exact Fin.elim0 i
        simp_rw [E,matrixOperator_zero hp0 hqv,integral_zero]
        exact add_nonneg (Real.sqrt_nonneg _) (mul_nonneg (by norm_num) ENNReal.toReal_nonneg)
      · exact (theoremB_pone_subquadratic (Nat.mul_pos (Nat.pos_of_ne_zero hN) (Nat.pos_of_ne_zero hN))
          (fun (i j : Fin N) => A i j) hq.le hq2).trans
          (add_le_add (hD0 N) (mul_le_mul_of_nonneg_left (hL0 N) (by norm_num)))
    filter_upwards [(sectionGaussian_sufficient μ A g hg hind hlaw hp0 hq.le hmean).2] with ω hω
    exact (infiniteSectionNorm_finite_iff _ hp0 hq0).mpr hω

theorem theoremC_pone_subquadratic_actual_iff {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (A : ℕ → ℕ → ℝ)
    (g : ℕ → ℕ → Ω → ℝ) (hg : ∀ i j, Measurable (g i j))
    (hind : iIndepFun (fun ij : ℕ×ℕ => g ij.1 ij.2) μ)
    (hlaw : ∀ i j, μ.map (g i j) = gaussianReal 0 1)
    {q : ℝ} (hq : 1 < q) (hq2 : q < 2) :
    (∀ᵐ ω ∂μ, ∃ S : ℝ, 0 ≤ S ∧ infiniteMatrixBound (fun i j => A i j*g i j ω) 1 q S) ↔
    (∃ S : ℝ, 0 ≤ S ∧ infiniteMatrixBound (fun i j => (A i j)^2) (1/2) (q/2) S) ∧
    rankedColumnNullCondition A (2*q/(2-q)) := by
  have hq0 : 0 < q := by linarith
  have He (ω : Ω) := infiniteSectionNorm_finite_iff (fun i j => A i j*g i j ω) (by norm_num : (0:ℝ)<1) hq0
  simp_rw [← He]
  rw [theoremC_pone_subquadratic_iff μ A g hg hind hlaw hq hq2,
      infiniteSectionNorm_finite_iff _ (by norm_num) (by positivity),
      rankedColumnNullCondition_iff A (by positivity)]

#print axioms theoremC_pone_subquadratic_iff
#print axioms theoremC_pone_subquadratic_actual_iff
end
end APSS
