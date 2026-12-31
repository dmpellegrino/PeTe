import RosWeightedGeometricNetGaussBridge
import RosWeightedGaussTransferTail
namespace RosWeighted
noncomputable section

theorem RosenthalV48_sampling_real (p : ℝ) (hp : 2 < p) :
    SamplingApproximation p (rosGaussianRealBeta p) realPhase := by
  apply real_sampling_conditional_gaussian p _ hp
  apply real_rowGaussianControl p _ hp
  intro ε hε
  obtain ⟨H₀,hH₀,h⟩ := real_gaussian_tail_uniform p ε (by linarith) hε
  exact ⟨H₀,hH₀,fun H hH V hV0 hV1 => h H V hH hV0 hV1⟩

theorem RosenthalV48_sampling_complex (p : ℝ) (hp : 2 < p) :
    SamplingApproximation p (rosGaussianComplexBeta p) complexPhase := by
  apply complex_sampling_conditional_gaussian p _ hp
  apply complex_rowGaussianControl p _ hp
  intro ε hε
  obtain ⟨H₀,hH₀,h⟩ := complex_gaussian_tail_uniform p ε (by linarith) hε
  exact ⟨H₀,hH₀,fun H hH V hV0 hV1 => h H V hH hV0 hV1⟩

#print axioms RosenthalV48_sampling_real
#print axioms RosenthalV48_sampling_complex
end
end RosWeighted
