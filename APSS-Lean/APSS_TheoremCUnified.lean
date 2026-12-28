import APSS_TheoremBUnified
import APSS_ConjectureCTransfer
import APSS_SectionInfinityCriteria
import APSS_SectionInfinityOneCriterion
import APSS_SectionCOneInfinity

open Set Filter MeasureTheory ProbabilityTheory GaussianMeasure
open scoped BigOperators ENNReal
namespace APSS
noncomputable section
set_option maxHeartbeats 1500000

/-- Extended section norm for every endpoint/interior exponent pair. -/
def APSSInfiniteOperator :
    APSSExtExponent → APSSExtExponent → (ℕ → ℕ → ℝ) → ℝ≥0∞
  | some p, some q, A => infiniteSectionNorm A p q
  | some p, none, A => infiniteSectionNormToInfinity A p
  | none, some q, A => infiniteSectionNormFromInfinity A q
  | none, none, A => infiniteSectionNormInfinityInfinity A

theorem APSSInfiniteOperator_eq_sections (p q : APSSExtExponent) (A : ℕ → ℕ → ℝ) :
    APSSInfiniteOperator p q A =
      ⨆ N : ℕ, ENNReal.ofReal (APSSFiniteOperator p q (fun (i j : Fin N) => A i j)) := by
  cases p with
  | none =>
    cases q with
    | none => rfl
    | some q =>
      by_cases hq : q=1
      · subst q
        simp only [APSSInfiniteOperator,infiniteSectionNormFromInfinity,APSSFiniteOperator,if_true]
        simp_rw [matrixFromInfinity_one_eq]
      · simp [APSSInfiniteOperator,infiniteSectionNormFromInfinity,APSSFiniteOperator,hq]
  | some p =>
    cases q <;> rfl

/-- Positive-section comparison only; N=0 contributes the zero expectation. -/
theorem uniform_mean_positive_sections_iff (F S : ℕ → ℝ) {c C : ℝ}
    (hc : 0 < c) (hC : 0 ≤ C) (h0 : F 0 ≤ 0)
    (h : ∀ N : ℕ, 0 < N → c*S N ≤ F N ∧ F N ≤ C*S N) :
    (∃ D : ℝ, 0 ≤ D ∧ ∀ N, F N ≤ D) ↔
      (∃ D : ℝ, 0 ≤ D ∧ ∀ N, 0 < N → S N ≤ D) := by
  constructor
  · rintro ⟨D,hD,H⟩
    exact ⟨D/c,div_nonneg hD hc.le,fun N hN => (le_div_iff₀ hc).mpr
      (by rw [mul_comm]; exact (h N hN).1.trans (H N))⟩
  · rintro ⟨D,hD,H⟩
    refine ⟨C*D,mul_nonneg hC hD,?_⟩
    intro N
    by_cases hN : N=0
    · subst N
      exact h0.trans (mul_nonneg hC hD)
    · have hN' := Nat.pos_of_ne_zero hN
      exact (h N hN').2.trans (mul_le_mul_of_nonneg_left (H N hN') hC)

/-- The all-exponent finite-section form of Conjecture C, using exactly the
same scale as the unified Theorem B and precisely the same LS premise. -/
theorem theoremC_all_exponents {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (A : ℕ → ℕ → ℝ)
    (g : ℕ → ℕ → Ω → ℝ) (hg : ∀ i j, Measurable (g i j))
    (hind : iIndepFun (fun ij : ℕ×ℕ => g ij.1 ij.2) μ)
    (hlaw : ∀ i j, μ.map (g i j) = gaussianReal 0 1)
    (p q : APSSExtExponent) (hp : APSSValidExponent p) (hq : APSSValidExponent q)
    (hLS : APSSCrossingLSRequired p q) :
    (∀ᵐ ω ∂μ, APSSInfiniteOperator p q (fun i j => A i j*g i j ω) < ⊤) ↔
      ∃ D : ℝ, 0 ≤ D ∧ ∀ N : ℕ, 0 < N →
        APSSTheoremBScale p q (fun (i j : Fin N) => A i j) ≤ D := by
  cases p with
  | none =>
      cases q with
      | none =>
          exact theoremC_infinityInfinity_scale_iff μ A g hg hind hlaw
      | some q =>
          by_cases hq1 : q=1
          · subst q
            simpa [APSSInfiniteOperator,APSSTheoremBScale] using theoremC_infinityOne_scale_iff μ A g hg hind hlaw
          · have hq' : 1 < q := lt_of_le_of_ne hq (Ne.symm hq1)
            simpa [APSSInfiniteOperator,APSSTheoremBScale,hq1] using
              theoremC_fromInfinity_scale_iff μ A g hg hind hlaw hq'
  | some p =>
      cases q with
      | none =>
          by_cases hp1 : p=1
          · subst p
            change (∀ᵐ ω ∂μ, infiniteSectionNormToInfinity (fun i j => A i j*g i j ω) 1 < ⊤) ↔ _
            rw [theoremC_oneInfinity_mean_iff μ A g hg hind hlaw]
            have h0 : theoremBEntryMean (fun (i j : Fin 0) => A i j) ≤ 0 := by
              unfold theoremBEntryMean
              simp_rw [sectionEntryMax_zero_dim,integral_zero]
              exact le_rfl
            apply uniform_mean_positive_sections_iff _ _ theoremB_crossing_lower_constant_pos (by norm_num : (0:ℝ)≤1) h0
            intro N hN
            have H := theoremB_oneToInfinity_two_sided (fun (i j : Fin N) => A i j)
            rw [theoremB_oneToInfinity] at H
            simpa [APSSTheoremBScale] using H
          · have hp' : 1 < p := lt_of_le_of_ne hp (Ne.symm hp1)
            simpa [APSSInfiniteOperator,APSSTheoremBScale,hp1] using
              theoremC_toInfinity_scale_iff μ A g hg hind hlaw hp'
      | some q =>
          have hp0 : 0 < p := by change 1≤p at hp; linarith
          have hq0 : 0 < q := by change 1≤q at hq; linarith
          change (∀ᵐ ω ∂μ, infiniteSectionNorm (fun i j => A i j*g i j ω) p q < ⊤) ↔ _
          have hmiff : (∀ᵐ ω ∂μ, infiniteSectionNorm (fun i j => A i j*g i j ω) p q < ⊤) ↔
              ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ,
                (∫ z, matrixOperator p q (gaussianMatrix (fun (i j : Fin N) => A i j) z) ∂stdGaussianE (N*N)) ≤ C := by
            by_cases he : q=1
            · subst q
              exact sectionGaussian_qone_mean_iff μ A g hg hind hlaw hp0
            · have hq' : 1 < q := lt_of_le_of_ne hq (Ne.symm he)
              have hqv : q.HolderConjugate (q/(q-1)) := (Real.holderConjugate_iff_eq_conjExponent hq').2 rfl
              exact conjectureC_uniform_mean_iff μ A g hg hind hlaw hp0 hqv
          rw [hmiff]
          obtain ⟨c,C,hc,hC,H⟩ := theoremB_all_exponents (some p) (some q) hp hq hLS
          have hzero : (∫ z, matrixOperator p q (gaussianMatrix (fun (i j : Fin 0) => A i j) z) ∂stdGaussianE (0*0)) ≤ 0 := by
            simp_rw [matrixOperator_zero_dim p q _ hp0 hq0,integral_zero]
            exact le_rfl
          exact uniform_mean_positive_sections_iff _ _ hc hC hzero
            (fun N hN => H N N hN hN _)

#print axioms APSSInfiniteOperator_eq_sections
#print axioms uniform_mean_positive_sections_iff
#print axioms theoremC_all_exponents
end
end APSS
