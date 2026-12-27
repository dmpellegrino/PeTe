import RosComplete

open scoped ENNReal
open RosMain RosUpper

/-- Theorem A, including the lower bound at each distortion D ≥ 1. -/
theorem RosenthalTheoremA (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : 2 < p.toReal) :
    (∃ D₀ H : ℝ, 1 ≤ D₀ ∧ 1 ≤ H ∧ ∀ D ≥ D₀, ∃ c : ℝ, 0 < c ∧
      ∀ n : ℕ, 0 < n → ∀ w : ℝ, 0 ≤ w → w ≤ 1 →
        Optimal p ℝ n w D c H ∧ Optimal p ℂ n w D c H) ∧
    (∀ D : ℝ, 1 ≤ D → ∃ c : ℝ, 0 < c ∧ ∀ n N : ℕ, 0 < n →
      ∀ w : ℝ, 0 ≤ w → w ≤ 1 →
        Fits p ℝ n N w D ∨ Fits p ℂ n N w D → c * target p.toReal w n ≤ N) :=
  ⟨RosComplete.theoremA p hp, fun _ hD => RosJS.lower hp hD⟩

#print RosComplex.lp
#print RosComplex.ros
#print RosMain.Fits
#print RosUpper.target
#print RosMain.Optimal
#check RosComplete.sections
#check RosJS.johnson_schechtman
#print RosenthalTheoremA
#print axioms RosComplete.sections
#print axioms RosJS.johnson_schechtman
#print axioms RosenthalTheoremA
