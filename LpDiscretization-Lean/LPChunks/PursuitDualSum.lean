import LPChunks.PursuitEnergyBudget

open scoped BigOperators

namespace PTInterlace

/-- The actual dual cost is subadditive, by the finite Minkowski
inequality from Mathlib 4.19. -/
theorem pursuit_dual_cost_add {M : ℕ} (Q : ℝ) (hQ : 2 ≤ Q)
    (a b : Fin M → ℝ) :
    pursuitDualCost Q (a+b) ≤ pursuitDualCost Q a+pursuitDualCost Q b := by
  have hpos : 0 < Q-1 := by linarith
  have hp : 1 ≤ Q/(Q-1) := (le_div_iff₀ hpos).2 (by linarith)
  have hrec : 1/(Q/(Q-1)) = (Q-1)/Q := by
    field_simp [show Q ≠ 0 by linarith, ne_of_gt hpos]
  have h := Real.Lp_add_le (Finset.univ : Finset (Fin M)) a b hp
  rw [hrec] at h
  simpa only [pursuitDualCost, Pi.add_apply] using h

/-- The cost of the accumulated normal vector, with the same
energy budget as the selected coefficients. -/
theorem pursuit_dual_sum_budget {M : ℕ} (Q T : ℝ) (hQ : 2 ≤ Q)
    (b : ℕ → Fin M → ℝ) (n : ℕ)
    (hbudget : (∑ k ∈ Finset.range n, pursuitDualCost Q (b k)) ≤ 1/(2*T)) :
    pursuitDualCost Q (∑ k ∈ Finset.range n, b k) ≤ 1/(2*T) := by
  have h1 : Q/(Q-1) ≠ 0 := by
    exact ne_of_gt (div_pos (by linarith) (by linarith))
  have h2 : (Q-1)/Q ≠ 0 := by
    exact ne_of_gt (div_pos (by linarith) (by linarith))
  have hz : pursuitDualCost Q (0 : Fin M → ℝ) = 0 := by
    simp [pursuitDualCost, Real.zero_rpow h1, Real.zero_rpow h2]
  exact (pursuit_aggregate_normal_cost (pursuitDualCost Q) hz
    (pursuit_dual_cost_add Q hQ) b n).trans hbudget

#print axioms pursuit_dual_cost_add
#print axioms pursuit_dual_sum_budget

end PTInterlace

