import APSS_SectionCPone
import APSS_SectionCrossingCriterion
open Set Filter MeasureTheory ProbabilityTheory GaussianMeasure
open scoped BigOperators ENNReal Topology
namespace APSS
noncomputable section
set_option maxHeartbeats 1500000

/-- At p=1 with q≥2, the uniform finite-section D1 + L scale
is exactly the pair of intrinsic infinite criteria. -/
theorem theoremC_pone_crossing_criteria_iff {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (A : ℕ → ℕ → ℝ)
    (g : ℕ → ℕ → Ω → ℝ) (hg : ∀ i j, Measurable (g i j))
    (hind : iIndepFun (fun ij : ℕ×ℕ => g ij.1 ij.2) μ)
    (hlaw : ∀ i j, μ.map (g i j) = gaussianReal 0 1)
    {q : ℝ} (hq : 0 < q) :
    (infiniteSectionNorm (fun i j => (A i j)^2) (1/2) (q/2) < ⊤ ∧
      (∫⁻ ω, (⨆ i : ℕ, ⨆ j : ℕ, ENNReal.ofReal |A i j*g i j ω|) ∂μ) < ⊤) ↔
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, gridSquareFunctionSup 1 q (fun (i j : Fin N) => A i j) +
      theoremBEntryMean (fun (i j : Fin N) => A i j) ≤ C := by
  have hp0 : 0 < (1:ℝ) := by norm_num
  constructor
  · rintro ⟨hD,hL⟩
    let D := Real.sqrt (infiniteSectionNorm (fun i j => (A i j)^2) (1/2) (q/2)).toReal
    let L := (∫⁻ ω, (⨆ i : ℕ, ⨆ j : ℕ, ENNReal.ofReal |A i j*g i j ω|) ∂μ).toReal
    have hD0 (N : ℕ) : gridSquareFunctionSup 1 q (fun (i j : Fin N) => A i j) ≤ D := by
      apply sectionSquare_bound hp0 hq A (Real.sqrt_nonneg _)
      rw [Real.sq_sqrt ENNReal.toReal_nonneg,ENNReal.ofReal_toReal hD.ne]
    have hL0 (N : ℕ) : theoremBEntryMean (fun (i j : Fin N) => A i j) ≤ L := by
      apply (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp
      rw [ENNReal.ofReal_toReal hL.ne,← sectionGaussian_entryMean_iSup μ A g hg hind hlaw]
      exact le_iSup (fun N : ℕ => ENNReal.ofReal (theoremBEntryMean (fun (i j : Fin N) => A i j))) N
    exact ⟨D+L,add_nonneg (Real.sqrt_nonneg _) ENNReal.toReal_nonneg,
      fun N => add_le_add (hD0 N) (hL0 N)⟩
  · rintro ⟨C,hC,H⟩
    have hD (N : ℕ) : 0 ≤ gridSquareFunctionSup 1 q (fun (i j : Fin N) => A i j) :=
      gridSquareFunctionSup_nonneg _ hp0 hq
    have hL (N : ℕ) : 0 ≤ theoremBEntryMean (fun (i j : Fin N) => A i j) :=
      integral_nonneg (fun z => absMaxOn_nonneg _ _)
    refine ⟨sectionSquare_finite_of_bound A hp0 hq hC (fun N => by linarith [H N,hL N]),?_⟩
    rw [← sectionGaussian_entryMean_iSup μ A g hg hind hlaw]
    exact (iSup_le fun N => ENNReal.ofReal_le_ofReal (by linarith [H N,hD N])).trans_lt ENNReal.ofReal_lt_top

/-- Full crossing endpoint of Theorem C, unconditional on the LS estimate. -/
theorem theoremC_pone_crossing_iff {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (A : ℕ → ℕ → ℝ)
    (g : ℕ → ℕ → Ω → ℝ) (hg : ∀ i j, Measurable (g i j))
    (hind : iIndepFun (fun ij : ℕ×ℕ => g ij.1 ij.2) μ)
    (hlaw : ∀ i j, μ.map (g i j) = gaussianReal 0 1)
    {q : ℝ} (hq2 : 2 ≤ q) :
    (∀ᵐ ω ∂μ, infiniteSectionNorm (fun i j => A i j*g i j ω) 1 q < ⊤) ↔
    infiniteSectionNorm (fun i j => (A i j)^2) (1/2) (q/2) < ⊤ ∧
    (∫⁻ ω, (⨆ i : ℕ, ⨆ j : ℕ, ENNReal.ofReal |A i j*g i j ω|) ∂μ) < ⊤ := by
  have hp0 : 0 < (1:ℝ) := by norm_num
  have hq0 : 0 < q := by linarith
  have hq : 1 < q := by linarith
  have hqv : q.HolderConjugate (q/(q-1)) := (Real.holderConjugate_iff_eq_conjExponent hq).2 rfl
  constructor
  · intro H
    obtain ⟨C,hC,hmean⟩ := sectionGaussian_necessary μ A g hg hind hlaw hp0 hqv H
    refine ⟨sectionSquare_finite_of_bound A hp0 hq0 (div_nonneg hC sectionGaussian_absMean_pos.le) (fun N => ?_),
      sectionGaussian_necessary_entry μ A g hg hind hlaw hp0 hqv H⟩
    apply (le_div_iff₀ sectionGaussian_absMean_pos).mpr
    rw [mul_comm]
    exact (theoremB_D1_lower (fun (i j : Fin N) => A i j) hp0 hq.le).trans (hmean N)
  · intro H
    obtain ⟨C,hC,hS⟩ := (theoremC_pone_crossing_criteria_iff μ A g hg hind hlaw hq0).mp H
    let K := gaussianMomentFactor q+3/gaussianMaxLowerConstant
    have hγ : 0 ≤ gaussianMomentFactor q := gaussianMomentFactor_nonneg q
    have hκ : 0 ≤ 3/gaussianMaxLowerConstant := by positivity [gaussianMaxLowerConstant_pos]
    have hK : 0 ≤ K := add_nonneg hγ hκ
    have hmean (N : ℕ) : (∫ z, matrixOperator 1 q
      (gaussianMatrix (fun (i j : Fin N) => A i j) z) ∂stdGaussianE (N*N)) ≤ K*C := by
      by_cases hN : N=0
      · subst N
        have E (z : GSpace (0*0)) : gaussianMatrix (fun (i j : Fin 0) => A i j) z = 0 := by
          funext i; exact Fin.elim0 i
        simp_rw [E,matrixOperator_zero hp0 hqv,integral_zero]
        positivity
      · have HD : 0 ≤ gridSquareFunctionSup 1 q (fun (i j : Fin N) => A i j) :=
          gridSquareFunctionSup_nonneg _ hp0 hq0
        have HL : 0 ≤ theoremBEntryMean (fun (i j : Fin N) => A i j) :=
          integral_nonneg (fun z => absMaxOn_nonneg _ _)
        refine (theoremB_pone_crossing (Nat.mul_pos (Nat.pos_of_ne_zero hN) (Nat.pos_of_ne_zero hN))
          (fun (i j : Fin N) => A i j) hq2).trans ?_
        calc
          _ ≤ gaussianMomentFactor q*C+(3/gaussianMaxLowerConstant)*C :=
            add_le_add (mul_le_mul_of_nonneg_left (by linarith [hS N]) hγ)
              (mul_le_mul_of_nonneg_left (by linarith [hS N]) hκ)
          _ = K*C := by dsimp [K]; ring
    filter_upwards [(sectionGaussian_sufficient μ A g hg hind hlaw hp0 hq.le hmean).2] with ω hω
    exact (infiniteSectionNorm_finite_iff _ hp0 hq0).mpr hω

theorem theoremC_pone_crossing_actual_iff {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (A : ℕ → ℕ → ℝ)
    (g : ℕ → ℕ → Ω → ℝ) (hg : ∀ i j, Measurable (g i j))
    (hind : iIndepFun (fun ij : ℕ×ℕ => g ij.1 ij.2) μ)
    (hlaw : ∀ i j, μ.map (g i j) = gaussianReal 0 1)
    {q : ℝ} (hq2 : 2 ≤ q) :
    (∀ᵐ ω ∂μ, ∃ S : ℝ, 0 ≤ S ∧ infiniteMatrixBound (fun i j => A i j*g i j ω) 1 q S) ↔
    (∃ S : ℝ, 0 ≤ S ∧ infiniteMatrixBound (fun i j => (A i j)^2) (1/2) (q/2) S) ∧
    (∫⁻ ω, (⨆ i : ℕ, ⨆ j : ℕ, ENNReal.ofReal |A i j*g i j ω|) ∂μ) < ⊤ := by
  have hq0 : 0 < q := by linarith
  have He (ω : Ω) := infiniteSectionNorm_finite_iff (fun i j => A i j*g i j ω) (by norm_num : (0:ℝ)<1) hq0
  simp_rw [← He]
  rw [theoremC_pone_crossing_iff μ A g hg hind hlaw hq2,
      infiniteSectionNorm_finite_iff _ (by norm_num) (by positivity)]

#print axioms theoremC_pone_crossing_criteria_iff
#print axioms theoremC_pone_crossing_iff
#print axioms theoremC_pone_crossing_actual_iff
end
end APSS
