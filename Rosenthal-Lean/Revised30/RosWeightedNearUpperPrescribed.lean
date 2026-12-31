import RosWeightedNearDelta
import RosWeightedCriticalUpperFinal
open scoped ENNReal
namespace RosWeighted
noncomputable section
variable {K : Type} [RCLike K]
theorem near_upper_prescribed (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : 2 < p.toReal)
    (beta : ℝ) (hbeta : 0 < beta) (phaseOK : K → Prop)
    (hsampling : SamplingApproximation p.toReal beta phaseOK)
    (A C : ℝ) (hA : 0 ≤ A) (hC : 0 ≤ C)
    (hframe : EuclideanFrame p.toReal K A C)
    (d e : ℝ) (hd : (2:ℝ)^(1/p.toReal) < d) (he : 1 < e) :
    ∃ D : ℝ, 0 < D ∧ ∀ (n : ℕ) (hn : 0 < n) (w : Fin n → ℝ),
      (∀ i, 0 ≤ w i) → (∀ i, w i ≤ 1) →
      ∃ N : ℕ, (N:ℝ) ≤ D*F p w 1 ∧ Fits p (K:=K) w d N ∧ FitsY p (K:=K) w e N := by
  obtain ⟨δ,hδ,hδ1,hδβ,hxd,hxe⟩ := near_delta p.toReal beta d e (by linarith) hbeta hd he
  obtain ⟨D,hD,h⟩ := near_upper_min p hp beta hbeta phaseOK hsampling A C hA hC hframe δ hδ hδ1 hδβ
  refine ⟨D,hD,?_⟩
  intro n hn w hw hw1
  obtain ⟨N,hN,hX,hY⟩ := h n hn w hw hw1
  exact ⟨N,hN,fits_increase p w hxd hX,fitsY_increase p w hxe hY⟩
theorem near_upper_real (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : 2 < p.toReal)
    (A C : ℝ) (hA : 0 ≤ A) (hC : 0 ≤ C) (hframe : EuclideanFrame p.toReal ℝ A C)
    (d e : ℝ) (hd : (2:ℝ)^(1/p.toReal) < d) (he : 1 < e) :
    ∃ D : ℝ, 0 < D ∧ ∀ (n : ℕ) (hn : 0 < n) (w : Fin n → ℝ),
      (∀ i, 0 ≤ w i) → (∀ i, w i ≤ 1) →
      ∃ N : ℕ, (N:ℝ) ≤ D*F p w 1 ∧ Fits p (K:=ℝ) w d N ∧ FitsY p (K:=ℝ) w e N :=
  near_upper_prescribed p hp _ (rosGaussianRealBeta_pos _ (by linarith)) realPhase
    (RosenthalV48_sampling_real _ hp) A C hA hC hframe d e hd he
theorem near_upper_complex (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : 2 < p.toReal)
    (A C : ℝ) (hA : 0 ≤ A) (hC : 0 ≤ C) (hframe : EuclideanFrame p.toReal ℂ A C)
    (d e : ℝ) (hd : (2:ℝ)^(1/p.toReal) < d) (he : 1 < e) :
    ∃ D : ℝ, 0 < D ∧ ∀ (n : ℕ) (hn : 0 < n) (w : Fin n → ℝ),
      (∀ i, 0 ≤ w i) → (∀ i, w i ≤ 1) →
      ∃ N : ℕ, (N:ℝ) ≤ D*F p w 1 ∧ Fits p (K:=ℂ) w d N ∧ FitsY p (K:=ℂ) w e N :=
  near_upper_prescribed p hp _ (rosGaussianComplexBeta_pos _ (by linarith)) complexPhase
    (RosenthalV48_sampling_complex _ hp) A C hA hC hframe d e hd he
#print axioms near_upper_prescribed
#print axioms near_upper_real
#print axioms near_upper_complex
end
end RosWeighted
