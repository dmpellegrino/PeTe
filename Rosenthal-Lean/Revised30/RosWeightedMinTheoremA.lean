import RosWeightedMinDim
open scoped ENNReal
namespace RosWeighted
noncomputable section
def MinBound (P : ℕ → Prop) (a b : ℝ) : Prop :=
    ∃ N : ℕ, minDimension P = (N : WithTop ℕ) ∧ P N ∧ a ≤ (N:ℝ) ∧ (N:ℝ) ≤ b
theorem minBound_of_bounds (P : ℕ → Prop) (a b : ℝ)
    (hl : ∀ N : ℕ, P N → a ≤ (N:ℝ)) (hu : ∃ N : ℕ, (N:ℝ) ≤ b ∧ P N) :
    MinBound P a b := by
  obtain ⟨M,hMb,hM⟩ := hu
  obtain ⟨N,hN,hP,hmin⟩ := minDimension_spec P ⟨M,hM⟩
  refine ⟨N,hN,hP,hl N hP,?_⟩
  exact (by exact_mod_cast hmin M hM : (N:ℝ) ≤ M).trans hMb
theorem RosenthalV48TheoremA_minimum (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : 2 < p.toReal) :
    ∃ c : ℝ, 0 < c ∧ ∀ eps : ℝ, 0 < eps →
    ∃ B : ℝ, 0 < B ∧ ∀ (n : ℕ), 0 < n → ∀ (w : Fin n → ℝ),
      (∀ i, 0 ≤ w i) → (∀ i, w i ≤ 1) → Antitone w →
      (∀ d : ℝ, (2:ℝ)^(1/p.toReal)+eps ≤ d →
        MinBound (fun N => Fits p (K:=ℝ) w d N) (c*F p w d) (B*F p w d) ∧
        MinBound (fun N => Fits p (K:=ℂ) w d N) (c*F p w d) (B*F p w d)) ∧
      (∀ d : ℝ, 1+eps ≤ d →
        MinBound (fun N => FitsY p (K:=ℝ) w d N) (c*F p w d) (B*F p w d) ∧
        MinBound (fun N => FitsY p (K:=ℂ) w d N) (c*F p w d) (B*F p w d)) := by
  obtain ⟨⟨c,hc,hl⟩,hu⟩ := RosenthalV48TheoremA p hp
  refine ⟨c,hc,?_⟩
  intro eps heps
  obtain ⟨B,hB,h⟩ := hu eps heps
  refine ⟨B,hB,?_⟩
  intro n hn w hw hw1 hm
  obtain ⟨hX,hY⟩ := h n hn w hw hw1 hm
  have h1 : 1 ≤ (2:ℝ)^(1/p.toReal) := Real.one_le_rpow (by norm_num) (by positivity)
  constructor
  · intro d hd
    have hd1 : 1 ≤ d := by linarith
    exact ⟨minBound_of_bounds _ _ _ (fun N hh => hl n N w d hn hd1 hw hw1 hm (Or.inl hh)) (hX d hd).1,
      minBound_of_bounds _ _ _ (fun N hh => hl n N w d hn hd1 hw hw1 hm (Or.inr (Or.inl hh))) (hX d hd).2⟩
  · intro d hd
    have hd1 : 1 ≤ d := by linarith
    exact ⟨minBound_of_bounds _ _ _ (fun N hh => hl n N w d hn hd1 hw hw1 hm (Or.inr (Or.inr (Or.inl hh)))) (hY d hd).1,
      minBound_of_bounds _ _ _ (fun N hh => hl n N w d hn hd1 hw hw1 hm (Or.inr (Or.inr (Or.inr hh)))) (hY d hd).2⟩
#print axioms minBound_of_bounds
#print axioms RosenthalV48TheoremA_minimum
end
end RosWeighted
