import RosWeightedCriticalUpperFits
import RosWeightedGeometricNetFinal
import RosWeightedGaussTransferBeta
open scoped ENNReal
namespace RosWeighted
noncomputable section
variable (p : ℝ≥0∞) [Fact (1 ≤ p)] {n : ℕ}

theorem RosenthalV48_critical_upper_real (hp : 2 < p.toReal) (w : Fin n → ℝ)
    (hw : ∀ j, 0 ≤ w j) (hw1 : ∀ j, w j ≤ 1) :
    ∃ N : ℕ, Fits p (K:=ℝ) w ((2:ℝ)^(1/p.toReal)) N :=
  critical_sampling_to_fits p hp w hw hw1 (rosGaussianRealBeta p.toReal)
    (rosGaussianRealBeta_pos _ (by linarith)) realPhase (RosenthalV48_sampling_real _ hp)

theorem RosenthalV48_critical_upper_complex (hp : 2 < p.toReal) (w : Fin n → ℝ)
    (hw : ∀ j, 0 ≤ w j) (hw1 : ∀ j, w j ≤ 1) :
    ∃ N : ℕ, Fits p (K:=ℂ) w ((2:ℝ)^(1/p.toReal)) N :=
  critical_sampling_to_fits p hp w hw hw1 (rosGaussianComplexBeta p.toReal)
    (rosGaussianComplexBeta_pos _ (by linarith)) complexPhase (RosenthalV48_sampling_complex _ hp)

#print axioms RosenthalV48_critical_upper_real
#print axioms RosenthalV48_critical_upper_complex
end
end RosWeighted
