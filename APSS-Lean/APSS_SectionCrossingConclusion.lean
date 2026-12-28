import APSS_SectionCrossingCriterion

open Set Filter MeasureTheory ProbabilityTheory GaussianMeasure
open scoped BigOperators ENNReal
namespace APSS
noncomputable section

/-- The first formulation of Theorem C in crossing, in terms of finite sections,
conditional only on the exact finite-dimensional LS estimate. -/
theorem theoremC_crossing_scale_iff_of_LS {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (A : ℕ → ℕ → ℝ)
    (g : ℕ → ℕ → Ω → ℝ) (hg : ∀ i j, Measurable (g i j))
    (hind : iIndepFun (fun ij : ℕ×ℕ => g ij.1 ij.2) μ)
    (hlaw : ∀ i j, μ.map (g i j) = gaussianReal 0 1)
    {p q : ℝ} (hp : 1 < p) (hp2 : p ≤ 2) (hq2 : 2 ≤ q)
    (hLS : LSFiniteCrossingUpper p q) :
    (∀ᵐ ω ∂μ, ∃ S : ℝ, 0 ≤ S ∧ infiniteMatrixBound (fun i j => A i j*g i j ω) p q S) ↔
      ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, theoremBCrossingScale p q (fun (i j : Fin N) => A i j) ≤ C := by
  have hq : 1 < q := by linarith
  have heq : (∀ᵐ ω ∂μ, ∃ S : ℝ, 0 ≤ S ∧ infiniteMatrixBound (fun i j => A i j*g i j ω) p q S) ↔
      (∀ᵐ ω ∂μ, infiniteSectionNorm (fun i j => A i j*g i j ω) p q < ⊤) := by
    constructor
    · intro H
      filter_upwards [H] with ω hω
      exact (infiniteSectionNorm_finite_iff _ (by linarith) (by linarith)).mpr hω
    · intro H
      filter_upwards [H] with ω hω
      exact (infiniteSectionNorm_finite_iff _ (by linarith) (by linarith)).mp hω
  exact heq.trans ((theoremC_crossing_iff_of_LS μ A g hg hind hlaw hp hp2 hq2 hLS).trans
    (sectionCrossing_criteria_iff_scale μ A g hg hind hlaw hp hq))

/-- Failure of the intrinsic crossing criterion forces a.s. divergence.
Unlike sufficiency, this is unconditional. -/
theorem theoremC_crossing_failure_probability_one {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (A : ℕ → ℕ → ℝ)
    (g : ℕ → ℕ → Ω → ℝ) (hg : ∀ i j, Measurable (g i j))
    (hind : iIndepFun (fun ij : ℕ×ℕ => g ij.1 ij.2) μ)
    (hlaw : ∀ i j, μ.map (g i j) = gaussianReal 0 1)
    {p q : ℝ} (hp : 1 < p) (hq : 1 < q)
    (hbad : ¬ sectionCrossingCriteria μ A g p q) :
    μ {ω | infiniteSectionNorm (fun i j => A i j*g i j ω) p q = ⊤} = 1 := by
  have hp0 : 0 < p := by linarith
  have hqv : q.HolderConjugate (q/(q-1)) := (Real.holderConjugate_iff_eq_conjExponent hq).2 rfl
  have hI : iIndepFun (fun ij : ℕ×ℕ => fun ω => A ij.1 ij.2*g ij.1 ij.2 ω) μ :=
    hind.comp (fun ij x => A ij.1 ij.2*x) (fun _ => measurable_const.mul measurable_id)
  rcases matrix_norm_zero_one μ (fun i j ω => A i j*g i j ω) hp0 hqv
    (fun i j => measurable_const.mul (hg i j)) hI with h | h
  · exfalso
    apply hbad
    apply sectionCrossing_necessary μ A g hg hind hlaw hp hq
    rw [ae_iff]
    simpa only [not_lt,top_le_iff] using h
  · exact h

/-- The equivalent section-scale failure statement requires no LS hypothesis. -/
theorem theoremC_crossing_scale_failure_probability_one {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (A : ℕ → ℕ → ℝ)
    (g : ℕ → ℕ → Ω → ℝ) (hg : ∀ i j, Measurable (g i j))
    (hind : iIndepFun (fun ij : ℕ×ℕ => g ij.1 ij.2) μ)
    (hlaw : ∀ i j, μ.map (g i j) = gaussianReal 0 1)
    {p q : ℝ} (hp : 1 < p) (hq : 1 < q)
    (hbad : ¬ ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, theoremBCrossingScale p q (fun (i j : Fin N) => A i j) ≤ C) :
    μ {ω | infiniteSectionNorm (fun i j => A i j*g i j ω) p q = ⊤} = 1 :=
  theoremC_crossing_failure_probability_one μ A g hg hind hlaw hp hq
    (fun H => hbad ((sectionCrossing_criteria_iff_scale μ A g hg hind hlaw hp hq).mp H))

#print axioms theoremC_crossing_scale_iff_of_LS
#print axioms theoremC_crossing_failure_probability_one
#print axioms theoremC_crossing_scale_failure_probability_one
end
end APSS
