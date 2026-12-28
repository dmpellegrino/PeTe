import APSS_TheoremACrossClosed
import APSS_TheoremAEndpoints

open Set MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal
namespace APSS
noncomputable section
set_option maxHeartbeats 1200000

/-- The complete finite-exponent interior of Theorem A: 1<q<p<∞, with the
exact dimension-free moment exponent and independent centered multipliers. -/
theorem theoremA_finite_complete {p q : ℝ} (hq : 1 < q) (hqp : q < p) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (m n : ℕ) [Nonempty (Fin m)] [Nonempty (Fin n)]
      (Ω : Type*) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (A : Fin m → Fin n → ℝ) (Z : Fin m → Fin n → Ω → ℝ) (K : ℝ),
    0 ≤ K →
    (∀ i j, Measurable (Z i j)) →
    iIndepFun (fun ij : Fin m × Fin n => Z ij.1 ij.2) μ →
    (∀ i j, Integrable (fun ω => |Z i j ω|^(absorptionExponent p q)) μ) →
    (∀ i j, (∫ ω, |Z i j ω|^(absorptionExponent p q) ∂μ) ≤ K^(absorptionExponent p q)) →
    (∀ i j, (∫ ω, Z i j ω ∂μ) = 0) →
    lpNorm (fun ω => matrixOperator p q (fun i j => A i j*Z i j ω))
      (ENNReal.ofReal (absorptionExponent p q)) μ ≤
      C*K*(matrixDOne p q A + matrixDualSup (p/(p-1)) (q/(q-1)) A) := by
  by_cases hp : p ≤ 2
  · exact theoremA_small_p hq hqp hp
  · by_cases hq2 : 2 ≤ q
    · exact theoremA_large_q hqp hq2
    · exact theoremA_cross hq (lt_of_not_ge hq2) (lt_of_not_ge hp)

#print axioms theoremA_finite_complete
end
end APSS
