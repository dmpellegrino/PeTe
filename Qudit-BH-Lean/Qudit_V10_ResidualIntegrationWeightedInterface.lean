/- Precise weighted theorem interface needed by residual iteration.
   This is a proposition, not an axiom. -/
import Qudit_V10_ResidualIntegrationComplement
import Qudit_V10_ExponentSelection
open scoped BigOperators
namespace QuditResidualIntegration
noncomputable section
open Classical QuditExponentSelection QuditMatrixLeft QuditBlockReduction
attribute [local instance 10000] QuditResidualIntegration.decEqUniform

def WeightedTermsEstimate (K : ℕ) [Nonempty (Fin K)] (C : ℝ) : Prop :=
  ∀ (ν J : Type) [Fintype ν] [Fintype J] (r : ℕ), 0 < r →
    ∀ (blk : ν→Fin r) (S : J→Supports ν r)
      (X : J→ν→ROp (Fin K)) (a : J→ℂ),
      (∀ i, retained (S i).val blk) →
      (∀ i v, v ∈ (S i).val → QuditLocalHS.normalizedTrace (X i v) = 0) →
      (∀ i v, v ∉ (S i).val → X i v = 1) →
      ∀ (w : Supports ν r→ℝ),
      QuditWeights.Admissible (fun R : Supports ν r => R.val) w →
      (∑ R, w R * ‖matrixHS (polynomial X (maskCoeff S R a))‖) ≤
        C^r * ‖polynomial X a‖

end
end QuditResidualIntegration
