import APSS_TheoremCUnifiedZeroOne
import APSS_SectionInfinityActual
open Set Filter MeasureTheory ProbabilityTheory GaussianMeasure
open scoped BigOperators ENNReal
namespace APSS
noncomputable section
set_option maxHeartbeats 350000

def APSSPositiveExponent : APSSExtExponent → Prop
  | none => True
  | some p => 0 < p

def APSSActualMatrixBound (p q : APSSExtExponent) (A : ℕ → ℕ → ℝ) (S : ℝ) : Prop :=
  match p, q with
  | some p, some q => infiniteMatrixBound A p q S
  | some p, none => infiniteMatrixBoundToInfinity A p S
  | none, some q => infiniteMatrixBoundFromInfinity A q S
  | none, none => infiniteMatrixBoundInfinityInfinity A S

theorem APSSActualMatrixBound_norm_iff (p q : APSSExtExponent)
    (A : ℕ → ℕ → ℝ) (hp : APSSPositiveExponent p) (hq : APSSPositiveExponent q)
    {S : ℝ} (hS : 0 ≤ S) :
    APSSInfiniteOperator p q A ≤ ENNReal.ofReal S ↔ APSSActualMatrixBound p q A S := by
  cases p with
  | none =>
    cases q with
    | none => exact infiniteSectionNormInfinityInfinity_le_iff A hS
    | some q => exact infiniteSectionNormFromInfinity_le_iff A hq hS
  | some p =>
    cases q with
    | none => exact infiniteSectionNormToInfinity_le_iff A hp hS
    | some q => exact infiniteSectionNorm_le_iff A hp hq hS

theorem APSSActualMatrixBound_finite_iff (p q : APSSExtExponent)
    (A : ℕ → ℕ → ℝ) (hp : APSSPositiveExponent p) (hq : APSSPositiveExponent q) :
    APSSInfiniteOperator p q A < ⊤ ↔
      ∃ S : ℝ, 0 ≤ S ∧ APSSActualMatrixBound p q A S := by
  constructor
  · intro h
    refine ⟨(APSSInfiniteOperator p q A).toReal,ENNReal.toReal_nonneg,
      (APSSActualMatrixBound_norm_iff p q A hp hq ENNReal.toReal_nonneg).mp ?_⟩
    rw [ENNReal.ofReal_toReal h.ne]
  · rintro ⟨S,hS,h⟩
    exact ((APSSActualMatrixBound_norm_iff p q A hp hq hS).mpr h).trans_lt ENNReal.ofReal_lt_top

theorem APSSValidExponent_positive (p : APSSExtExponent) (h : APSSValidExponent p) :
    APSSPositiveExponent p := by
  cases p with
  | none => trivial
  | some p =>
    change 1 ≤ p at h
    exact lt_of_lt_of_le (by norm_num) h

theorem theoremC_all_exponents_actual {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (A : ℕ → ℕ → ℝ)
    (g : ℕ → ℕ → Ω → ℝ) (hg : ∀ i j, Measurable (g i j))
    (hind : iIndepFun (fun ij : ℕ×ℕ => g ij.1 ij.2) μ)
    (hlaw : ∀ i j, μ.map (g i j) = gaussianReal 0 1)
    (p q : APSSExtExponent) (hp : APSSValidExponent p) (hq : APSSValidExponent q)
    (hLS : APSSCrossingLSRequired p q) :
    (∀ᵐ ω ∂μ, ∃ S : ℝ, 0 ≤ S ∧ APSSActualMatrixBound p q (fun i j => A i j*g i j ω) S) ↔
      ∃ D : ℝ, 0 ≤ D ∧ ∀ N : ℕ, 0 < N →
        APSSTheoremBScale p q (fun (i j : Fin N) => A i j) ≤ D := by
  simp_rw [← APSSActualMatrixBound_finite_iff p q _ (APSSValidExponent_positive p hp)
    (APSSValidExponent_positive q hq)]
  exact theoremC_all_exponents μ A g hg hind hlaw p q hp hq hLS

#print axioms APSSActualMatrixBound_norm_iff
#print axioms APSSActualMatrixBound_finite_iff
#print axioms APSSValidExponent_positive
#print axioms theoremC_all_exponents_actual
end
end APSS
