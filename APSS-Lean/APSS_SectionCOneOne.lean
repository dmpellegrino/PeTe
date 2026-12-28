import APSS_SectionCPoneD2
import APSS_SectionQOneCriterion
import APSS_SectionInfinityNorms
open Set Filter MeasureTheory ProbabilityTheory GaussianMeasure
open scoped BigOperators ENNReal Topology
namespace APSS
noncomputable section
set_option maxHeartbeats 1500000

/-- The remaining finite corner p=q=1, with exact manuscript rank and D1. -/
theorem theoremC_one_one_iff {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (A : ℕ → ℕ → ℝ)
    (g : ℕ → ℕ → Ω → ℝ) (hg : ∀ i j, Measurable (g i j))
    (hind : iIndepFun (fun ij : ℕ×ℕ => g ij.1 ij.2) μ)
    (hlaw : ∀ i j, μ.map (g i j) = gaussianReal 0 1) :
    (∀ᵐ ω ∂μ, infiniteSectionNorm (fun i j => A i j*g i j ω) 1 1 < ⊤) ↔
    infiniteSectionNorm (fun i j => (A i j)^2) (1/2) (1/2) < ⊤ ∧
    infiniteRankedColumnValue A 2 < ⊤ := by
  have hp0 : 0 < (1:ℝ) := by norm_num
  have hs : 0 < (2:ℝ) := by norm_num
  constructor
  · intro H
    obtain ⟨C,hC,hmean⟩ := sectionGaussian_qone_necessary μ A g hg hind hlaw hp0 H
    refine ⟨sectionSquare_finite_of_bound A hp0 hp0 (div_nonneg hC sectionGaussian_absMean_pos.le) (fun N => ?_),
      sectionRanked_finite_of_bound A hs (D := C/(theoremBLowerConstant/2)) (fun N => ?_)⟩
    · apply (le_div_iff₀ sectionGaussian_absMean_pos).mpr
      rw [mul_comm]
      exact (theoremB_D1_lower (fun (i j : Fin N) => A i j) hp0 le_rfl).trans (hmean N)
    · by_cases hN : N=0
      · subst N
        simp [rankedColumnNorm,weakRankValue]
        exact div_nonneg hC (by positivity [theoremBLowerConstant_pos])
      · have hc : 0 < theoremBLowerConstant/2 := by positivity [theoremBLowerConstant_pos]
        apply (le_div_iff₀ hc).mpr
        rw [mul_comm]
        have H1 := (theoremB_pone_subquadratic_exact (Nat.mul_pos (Nat.pos_of_ne_zero hN) (Nat.pos_of_ne_zero hN))
          (fun (i j : Fin N) => A i j) (q := 1) le_rfl (by norm_num)).1
        have HD1 := gridSquareFunctionSup_nonneg (fun (i j : Fin N) => A i j) hp0 hp0
        have HD2 := theoremBPOneD2_nonneg 1 (fun (i j : Fin N) => A i j)
        have H2 : rankedColumnNorm 2 (fun (i j : Fin N) => A i j) ≤ theoremBPOneLowScale 1 (fun (i j : Fin N) => A i j) := by
          unfold theoremBPOneLowScale
          norm_num
          linarith
        exact (mul_le_mul_of_nonneg_left H2 hc.le).trans (H1.trans (hmean N))
  · rintro ⟨hD,hL⟩
    let D := Real.sqrt (infiniteSectionNorm (fun i j => (A i j)^2) (1/2) (1/2)).toReal
    let L := (infiniteRankedColumnValue A 2).toReal
    have hD0 (N : ℕ) : gridSquareFunctionSup 1 1 (fun (i j : Fin N) => A i j) ≤ D := by
      apply sectionSquare_bound hp0 hp0 A (Real.sqrt_nonneg _)
      rw [Real.sq_sqrt ENNReal.toReal_nonneg,ENNReal.ofReal_toReal hD.ne]
    have hL0 (N : ℕ) : rankedColumnNorm 2 (fun (i j : Fin N) => A i j) ≤ L := by
      have H := le_iSup (fun N : ℕ => ENNReal.ofReal (weakRankValue (fun j : Fin N => sectionColumnNorm A 2 N j))) N
      rw [infiniteRankedColumnValue_eq_sections A hs,← ENNReal.ofReal_toReal hL.ne] at H
      exact (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp H
    have hmean (N : ℕ) : (∫ z, matrixOperator 1 1
      (gaussianMatrix (fun (i j : Fin N) => A i j) z) ∂stdGaussianE (N*N)) ≤ D+3*L := by
      by_cases hN : N=0
      · subst N
        have E (z : GSpace (0*0)) : gaussianMatrix (fun (i j : Fin 0) => A i j) z = 0 := by
          funext i; exact Fin.elim0 i
        simp_rw [E,qone_operator_zero hp0,integral_zero]
        exact add_nonneg (Real.sqrt_nonneg _) (mul_nonneg (by norm_num) ENNReal.toReal_nonneg)
      · have H := theoremB_pone_subquadratic (Nat.mul_pos (Nat.pos_of_ne_zero hN) (Nat.pos_of_ne_zero hN))
          (fun (i j : Fin N) => A i j) (q := 1) le_rfl (by norm_num)
        norm_num at H
        exact H.trans (add_le_add (hD0 N) (mul_le_mul_of_nonneg_left (hL0 N) (by norm_num)))
    exact (sectionGaussian_qone_mean_iff μ A g hg hind hlaw hp0).mpr
      ⟨D+3*L,add_nonneg (Real.sqrt_nonneg _) (mul_nonneg (by norm_num) ENNReal.toReal_nonneg),hmean⟩

/-- The dual square map is ℓ∞→ℓ∞ at p=q=1, and it is redundant:
the weak column norm controls the squared ℓ₂ column sums. -/
theorem theoremC_one_one_D2 (A : ℕ → ℕ → ℝ)
    (hL : infiniteRankedColumnValue A 2 < ⊤) :
    infiniteSectionNormInfinityInfinity (fun j i => (A i j)^2) < ⊤ := by
  rw [infiniteSectionNormInfinityInfinity_dual]
  let L := (infiniteRankedColumnValue A 2).toReal
  let C := L/Real.sqrt (Real.log 2)
  have hκ : 0 < Real.sqrt (Real.log 2) := Real.sqrt_pos.mpr (Real.log_pos (by norm_num))
  have hC : 0 ≤ C := div_nonneg ENNReal.toReal_nonneg hκ.le
  have hcrit : infiniteRankedColumnCriterion A 2 L := (infiniteRankedColumnValue_le_iff A 2 L).mp
    (by rw [ENNReal.ofReal_toReal hL.ne])
  have hcol (N j : ℕ) : sectionColumnNorm A 2 N j ≤ C := by
    obtain ⟨i,hi,H⟩ := hcrit {j} (Finset.singleton_nonempty j)
    have E : i=j := Finset.mem_singleton.mp hi
    subst i
    simp only [Finset.card_singleton,Nat.cast_one,show (1:ℝ)+1=2 by norm_num] at H
    have H' : ENNReal.ofReal (sectionColumnNorm A 2 N j)*ENNReal.ofReal (Real.sqrt (Real.log 2)) ≤ ENNReal.ofReal L :=
      (mul_le_mul_right' (le_iSup (fun N => ENNReal.ofReal (sectionColumnNorm A 2 N j)) N) _).trans H
    rw [← ENNReal.ofReal_mul (sectionColumnNorm_nonneg A 2 N j)] at H'
    exact (le_div_iff₀ hκ).mpr ((ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp H')
  apply lt_of_le_of_lt _ (ENNReal.ofReal_lt_top (r := C^2))
  apply iSup_le
  intro N
  apply ENNReal.ofReal_le_ofReal
  by_cases hN : N=0
  · subst N
    rw [matrixOperator_zero_dim _ _ _ (by norm_num) (by norm_num)]
    exact sq_nonneg _
  · rw [theoremB_small_input_operator (Nat.pos_of_ne_zero hN) _ (by norm_num) (by norm_num) (by norm_num)]
    unfold gridWeakColumnSup
    letI : Nonempty (Fin N) := ⟨⟨0,Nat.pos_of_ne_zero hN⟩⟩
    apply csSup_le (Set.range_nonempty _)
    rintro _ ⟨j,rfl⟩
    change (∑ i : Fin N, |(A i j)^2|^(1:ℝ))^(1/(1:ℝ)) ≤ C^2
    have H := pow_le_pow_left₀ (sectionColumnNorm_nonneg A 2 N j) (hcol N j) 2
    unfold sectionColumnNorm at H
    rw [← Real.rpow_natCast (n := 2),← Real.rpow_mul (by positivity)] at H
    norm_num [abs_pow,Real.rpow_two] at H ⊢
    exact H

theorem theoremC_one_one_actual_iff {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (A : ℕ → ℕ → ℝ)
    (g : ℕ → ℕ → Ω → ℝ) (hg : ∀ i j, Measurable (g i j))
    (hind : iIndepFun (fun ij : ℕ×ℕ => g ij.1 ij.2) μ)
    (hlaw : ∀ i j, μ.map (g i j) = gaussianReal 0 1) :
    (∀ᵐ ω ∂μ, ∃ S : ℝ, 0 ≤ S ∧ infiniteMatrixBound (fun i j => A i j*g i j ω) 1 1 S) ↔
    (∃ S : ℝ, 0 ≤ S ∧ infiniteMatrixBound (fun i j => (A i j)^2) (1/2) (1/2) S) ∧
    infiniteSectionNormInfinityInfinity (fun j i => (A i j)^2) < ⊤ ∧
    rankedColumnNullCondition A 2 := by
  have hp : 0 < (1:ℝ) := by norm_num
  have He (ω : Ω) := infiniteSectionNorm_finite_iff (fun i j => A i j*g i j ω) hp hp
  simp_rw [← He]
  rw [theoremC_one_one_iff μ A g hg hind hlaw]
  constructor
  · rintro ⟨hD,hL⟩
    exact ⟨(infiniteSectionNorm_finite_iff _ (by norm_num) (by norm_num)).mp hD,
      theoremC_one_one_D2 A hL,(rankedColumnNullCondition_iff A (by norm_num)).mp hL⟩
  · rintro ⟨hD,_,hL⟩
    exact ⟨(infiniteSectionNorm_finite_iff _ (by norm_num) (by norm_num)).mpr hD,
      (rankedColumnNullCondition_iff A (by norm_num)).mpr hL⟩

#print axioms theoremC_one_one_iff
#print axioms theoremC_one_one_D2
#print axioms theoremC_one_one_actual_iff
end
end APSS
