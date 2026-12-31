import RosWeightedY

open scoped ENNReal
open RosWeighted

/-- The lower estimate in Theorem A of the revised manuscript.
All four combinations of norm (X or Y) and scalar field are included. -/
theorem RosenthalV48TheoremA_lower (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : 2 < p.toReal) :
    ∃ c : ℝ, 0 < c ∧ ∀ (n N : ℕ) (w : Fin n → ℝ) (D : ℝ),
      0 < n → 1 ≤ D → (∀ i, 0 ≤ w i) → (∀ i, w i ≤ 1) → Antitone w →
      (Fits p (K:=ℝ) w D N ∨ Fits p (K:=ℂ) w D N ∨
       FitsY p (K:=ℝ) w D N ∨ FitsY p (K:=ℂ) w D N) →
        c*F p w D ≤ (N:ℝ) := by
  obtain ⟨K,hK,h⟩ := RosWeighted.theoremA_lower p hp
  refine ⟨K⁻¹, inv_pos.mpr hK, ?_⟩
  intro n N w D hn hD hw hw' hm hf
  rw [inv_mul_le_iff₀ hK]
  exact h n N w D hn hD hw hw' hm hf

#print RosWeighted.X
#print RosWeighted.Y
#print RosWeighted.F
#print RosWeighted.Fits
#print RosWeighted.FitsY
#print RosenthalV48TheoremA_lower
#print axioms RosenthalV48TheoremA_lower
