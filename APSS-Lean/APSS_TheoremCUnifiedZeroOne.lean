import APSS_TheoremCUnified
import APSS_SectionAllEndpointZeroOne
import APSS_SectionCrossingCriterion

open Set Filter MeasureTheory ProbabilityTheory GaussianMeasure
open scoped BigOperators ENNReal
namespace APSS
noncomputable section
set_option maxHeartbeats 1500000

/-- One zero-one law for all exponent pairs, without any Gaussian or LS premise. -/
theorem APSS_all_exponents_zero_one {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (M : ℕ → ℕ → Ω → ℝ)
    (p q : APSSExtExponent) (hp : APSSValidExponent p) (hq : APSSValidExponent q)
    (hm : ∀ i j, Measurable (M i j))
    (hind : iIndepFun (fun ij : ℕ×ℕ => M ij.1 ij.2) μ) :
    μ {ω | APSSInfiniteOperator p q (fun i j => M i j ω) = ⊤} = 0 ∨
      μ {ω | APSSInfiniteOperator p q (fun i j => M i j ω) = ⊤} = 1 := by
  cases p with
  | none =>
    cases q with
    | none => exact section_infinityInfinity_zero_one μ M hm hind
    | some q => exact section_fromInfinity_zero_one μ M hq hm hind
  | some p =>
    cases q with
    | none => exact section_toInfinity_zero_one μ M hp hm hind
    | some q =>
      have hp0 : 0 < p := by change 1≤p at hp; linarith
      by_cases hq1 : q=1
      · subst q
        exact qone_matrix_norm_zero_one μ M hp0 hm hind
      · have hq' : 1 < q := lt_of_le_of_ne hq (Ne.symm hq1)
        have hqv : q.HolderConjugate (q/(q-1)) := (Real.holderConjugate_iff_eq_conjExponent hq').2 rfl
        exact matrix_norm_zero_one μ M hp0 hqv hm hind

/-- Unlike sufficiency, necessity of the scale criterion does not require LS. -/
theorem theoremC_all_exponents_necessary {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (A : ℕ → ℕ → ℝ)
    (g : ℕ → ℕ → Ω → ℝ) (hg : ∀ i j, Measurable (g i j))
    (hind : iIndepFun (fun ij : ℕ×ℕ => g ij.1 ij.2) μ)
    (hlaw : ∀ i j, μ.map (g i j) = gaussianReal 0 1)
    (p q : APSSExtExponent) (hp : APSSValidExponent p) (hq : APSSValidExponent q)
    (hfin : ∀ᵐ ω ∂μ, APSSInfiniteOperator p q (fun i j => A i j*g i j ω) < ⊤) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ N : ℕ, 0 < N →
      APSSTheoremBScale p q (fun (i j : Fin N) => A i j) ≤ D := by
  by_cases hLS : APSSCrossingLSRequired p q
  · exact (theoremC_all_exponents μ A g hg hind hlaw p q hp hq hLS).mp hfin
  · cases p with
    | none => exact (hLS trivial).elim
    | some p =>
      cases q with
      | none => exact (hLS trivial).elim
      | some q =>
        change ¬ (1 < p → p ≤ 2 → 2 ≤ q → LSFiniteCrossingUpper p q) at hLS
        push_neg at hLS
        obtain ⟨hp1,hp2,hq2,_⟩ := hLS
        have hq1 : 1 < q := by linarith
        have H := sectionCrossing_necessary μ A g hg hind hlaw hp1 hq1 hfin
        obtain ⟨D,hD,HD⟩ := (sectionCrossing_criteria_iff_scale μ A g hg hind hlaw hp1 hq1).mp H
        refine ⟨D,hD,fun N _ => ?_⟩
        have hqp : ¬ q < p := by linarith
        simp [APSSTheoremBScale,ne_of_gt hq1,ne_of_gt hp1,conjectureB_interiorScale,hqp,
          not_lt_of_ge hq2,not_lt_of_ge hp2]
        exact HD N

/-- Failure of the unified finite-scale criterion forces a.s. divergence;
this direction does not require the LS assumption in any regime. -/
theorem theoremC_all_exponents_failure_probability_one {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (A : ℕ → ℕ → ℝ)
    (g : ℕ → ℕ → Ω → ℝ) (hg : ∀ i j, Measurable (g i j))
    (hind : iIndepFun (fun ij : ℕ×ℕ => g ij.1 ij.2) μ)
    (hlaw : ∀ i j, μ.map (g i j) = gaussianReal 0 1)
    (p q : APSSExtExponent) (hp : APSSValidExponent p) (hq : APSSValidExponent q)
    (hbad : ¬ ∃ D : ℝ, 0 ≤ D ∧ ∀ N : ℕ, 0 < N →
      APSSTheoremBScale p q (fun (i j : Fin N) => A i j) ≤ D) :
    μ {ω | APSSInfiniteOperator p q (fun i j => A i j*g i j ω) = ⊤} = 1 := by
  have hI : iIndepFun (fun ij : ℕ×ℕ => fun ω => A ij.1 ij.2*g ij.1 ij.2 ω) μ :=
    hind.comp (fun ij x => A ij.1 ij.2*x) (fun _ => measurable_const.mul measurable_id)
  rcases APSS_all_exponents_zero_one μ (fun i j ω => A i j*g i j ω) p q hp hq
    (fun i j => measurable_const.mul (hg i j)) hI with h | h
  · exfalso
    apply hbad
    apply theoremC_all_exponents_necessary μ A g hg hind hlaw p q hp hq
    rw [ae_iff]
    simpa only [not_lt,top_le_iff] using h
  · exact h

#print axioms APSS_all_exponents_zero_one
#print axioms theoremC_all_exponents_necessary
#print axioms theoremC_all_exponents_failure_probability_one
end
end APSS
