import RosWeightedLargeDistUniform
open scoped ENNReal
namespace RosWeighted
noncomputable section
theorem theoremA_upper_real_of_frame (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : 2 < p.toReal)
    (A C : ℝ) (hA : 0 ≤ A) (hC : 0 ≤ C) (hframe : EuclideanFrame p.toReal ℝ A C)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ B : ℝ, 0 < B ∧ ∀ (n : ℕ) (hn : 0 < n) (w : Fin n → ℝ),
      (∀ i, 0 ≤ w i) → (∀ i, w i ≤ 1) →
      (∀ d : ℝ, (2:ℝ)^(1/p.toReal)+ε ≤ d → ∃ N : ℕ, (N:ℝ) ≤ B*F p w d ∧ Fits p (K:=ℝ) w d N) ∧
      (∀ e : ℝ, 1+ε ≤ e → ∃ N : ℕ, (N:ℝ) ≤ B*F p w e ∧ FitsY p (K:=ℝ) w e N) :=
  theoremA_upper_uniform p hp _ (rosGaussianRealBeta_pos _ (by linarith)) realPhase
    (RosenthalV48_sampling_real _ hp) A C hA hC hframe _ _ (by linarith) (by linarith)

theorem theoremA_upper_complex_of_frame (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : 2 < p.toReal)
    (A C : ℝ) (hA : 0 ≤ A) (hC : 0 ≤ C) (hframe : EuclideanFrame p.toReal ℂ A C)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ B : ℝ, 0 < B ∧ ∀ (n : ℕ) (hn : 0 < n) (w : Fin n → ℝ),
      (∀ i, 0 ≤ w i) → (∀ i, w i ≤ 1) →
      (∀ d : ℝ, (2:ℝ)^(1/p.toReal)+ε ≤ d → ∃ N : ℕ, (N:ℝ) ≤ B*F p w d ∧ Fits p (K:=ℂ) w d N) ∧
      (∀ e : ℝ, 1+ε ≤ e → ∃ N : ℕ, (N:ℝ) ≤ B*F p w e ∧ FitsY p (K:=ℂ) w e N) :=
  theoremA_upper_uniform p hp _ (rosGaussianComplexBeta_pos _ (by linarith)) complexPhase
    (RosenthalV48_sampling_complex _ hp) A C hA hC hframe _ _ (by linarith) (by linarith)

#print axioms theoremA_upper_real_of_frame
#print axioms theoremA_upper_complex_of_frame
end
end RosWeighted
