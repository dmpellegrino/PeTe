import RosWeightedNearUpperPrescribed
import RosWeightedEndpointFits
open scoped ENNReal
namespace RosWeighted
noncomputable section
theorem critical_threshold_real (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : 2 < p.toReal)
    (d : ℝ) (hd : 0 ≤ d) :
    (∀ (n : ℕ) (w : Fin n → ℝ), (∀ i, 0 ≤ w i) → (∀ i, w i ≤ 1) →
      ∃ N : ℕ, Fits p (K:=ℝ) w d N) ↔ (2:ℝ)^(1/p.toReal) ≤ d := by
  constructor
  · intro h
    apply endpoint_critical_lower_fits (K:=ℝ) p hp d hd
    intro n w hw hw1
    exact h n (fun _ => w) (fun _ => hw.le) (fun _ => hw1)
  · intro h n w hw hw1
    obtain ⟨N,hN⟩ := RosenthalV48_critical_upper_real p hp w hw hw1
    exact ⟨N, fits_increase p w h hN⟩
theorem critical_threshold_complex (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : 2 < p.toReal)
    (d : ℝ) (hd : 0 ≤ d) :
    (∀ (n : ℕ) (w : Fin n → ℝ), (∀ i, 0 ≤ w i) → (∀ i, w i ≤ 1) →
      ∃ N : ℕ, Fits p (K:=ℂ) w d N) ↔ (2:ℝ)^(1/p.toReal) ≤ d := by
  constructor
  · intro h
    apply endpoint_critical_lower_fits (K:=ℂ) p hp d hd
    intro n w hw hw1
    exact h n (fun _ => w) (fun _ => hw.le) (fun _ => hw1)
  · intro h n w hw hw1
    obtain ⟨N,hN⟩ := RosenthalV48_critical_upper_complex p hp w hw hw1
    exact ⟨N, fits_increase p w h hN⟩
#print axioms critical_threshold_real
#print axioms critical_threshold_complex
end
end RosWeighted
