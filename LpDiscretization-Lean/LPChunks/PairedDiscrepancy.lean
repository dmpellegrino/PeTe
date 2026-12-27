import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

namespace PTPaired

/-- The three classes of constraints in Section 5 fit within the
Lovett--Meka budget, including both classes with zero threshold. -/
theorem paired_total_constraint_budget (M B outside costs : ℝ)
    (hM : 0 ≤ M) (hB : B ≤ M/64)
    (ho : outside ≤ M/128) (hc : costs ≤ M/128) :
    B+outside+costs ≤ M/16 := by
  linarith only [hM, hB, ho, hc]

#print axioms paired_total_constraint_budget

end PTPaired

