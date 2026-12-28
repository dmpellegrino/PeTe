import FarmerJohnson.CKProfileUnion
import FarmerJohnson.CKFiniteCriterion

/-! Equality between the original deterministic cost of the finite
criterion and its compressed integer-profile form. -/
open scoped BigOperators
namespace FarmerJohnson.CK
noncomputable section

theorem expansionCost_eq_balanced_sum (h : ℝ) (n : ℕ) :
    expansionCost h n =
      ∑ z : Finset (LiftFiber n) × Finset (LiftFiber n),
        if BalancedNeighborhoodPair h z.1 z.2 then witnessPairWeight z.1 z.2 else 0 := by
  classical
  unfold expansionCost
  apply Finset.sum_congr rfl
  intro z _
  change (if SmallNeighborhoodPair h z.1 z.2 then witnessPairWeight z.1 z.2 else 0) = _
  by_cases hs : SmallNeighborhoodPair h z.1 z.2
  · rw [if_pos hs]
    by_cases hb : BalancedNeighborhoodPair h z.1 z.2
    · rw [if_pos hb]
    · rw [if_neg hb]
      by_contra hn
      exact hb ⟨hs,profile_le_of_nonzero_weight z.1 z.2 hs.2.2.1 hn⟩
  · rw [if_neg hs,if_neg (fun hb : BalancedNeighborhoodPair h z.1 z.2 => hs hb.1)]

theorem expansionCost_eq_profile_sum (h : ℝ) (n : ℕ) :
    expansionCost h n =
      ∑ p : LiftProfile n,
        (∏ i : Fin 4, n.choose (p i).2.val * (p i).2.val.choose (p i).1.val : ℕ) *
          (if ProfileCondition h p then profileWeight p else 0) := by
  rw [expansionCost_eq_balanced_sum,balanced_pair_sum_eq_nested]
  exact sum_liftProfile (fun p => if ProfileCondition h p then profileWeight p else 0)

end
end FarmerJohnson.CK
#print axioms FarmerJohnson.CK.expansionCost_eq_balanced_sum
#print axioms FarmerJohnson.CK.expansionCost_eq_profile_sum
