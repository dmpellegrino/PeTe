import FarmerJohnson.LpTwoDualDensity

/-! The finite-coordinate dual approximants converge in operator norm.
Consequently the contractive recovery map is the inverse of the canonical
double-dual inclusion, proving actual reflexivity. -/
open scoped BigOperators ENNReal NNReal Topology
open Filter
namespace FarmerJohnson.Bidual
open NormedSpace
noncomputable section
variable {J : Type*} [DecidableEq J] (E : J → Type*)
  [∀ j, NormedAddCommGroup (E j)] [∀ j, NormedSpace ℝ (E j)]
  [∀ j, FiniteDimensional ℝ (E j)]

omit [∀ j, FiniteDimensional ℝ (E j)] in
theorem dualFamily_finiteDual (s : Finset J) (g : ∀ j, Dual ℝ (E j)) (j : J) :
    dualFamily E (finiteDual E s g) j = if j ∈ s then g j else 0 := by
  ext x
  rw [dualFamily_apply,finiteDual_apply]
  by_cases hj : j ∈ s
  · rw [if_pos hj,Finset.sum_eq_single j]
    · rw [lp.single_apply_self]
    · intro i _ hij
      rw [lp.single_apply_ne _ _ _ hij,map_zero]
    · exact fun h => False.elim (h hj)
  · rw [if_neg hj]
    have h : (∑ i ∈ s, g i (lp.single 2 j x i)) = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      have hne : i ≠ j := fun h => hj (h ▸ hi)
      rw [lp.single_apply_ne _ _ _ hne,map_zero]
    exact h

omit [∀ j, FiniteDimensional ℝ (E j)] in
theorem dualFamily_sub (f g : Dual ℝ (L2Sum E)) (j : J) :
    dualFamily E (f-g) j = dualFamily E f j-dualFamily E g j := by ext x; rfl

theorem finiteDual_approx_norm (f : Dual ℝ (L2Sum E)) (s : Finset J) :
    ‖f-finiteDual E s (dualFamily E f)‖ ≤
      ‖dualFamilyLp E f - ∑ j ∈ s, lp.single 2 j (dualFamily E f j)‖ := by
  let v := dualFamilyLp E f - ∑ j ∈ s, lp.single 2 j (dualFamily E f j)
  apply dual_norm_le_family E _ ‖v‖ (norm_nonneg _)
  intro t
  have h (j : J) : dualFamily E (f-finiteDual E s (dualFamily E f)) j = v j := by
    rw [dualFamily_sub,dualFamily_finiteDual]
    simp [v,lp.coeFn_sub,lp.coeFn_sum,lp.coeFn_single,Finset.sum_apply,Finset.sum_pi_single,dualFamilyLp_apply]
  simp_rw [h]
  exact lpTwo_partial_squares _ t v

theorem finiteDual_tendsto (f : Dual ℝ (L2Sum E)) :
    Tendsto (fun s : Finset J => finiteDual E s (dualFamily E f)) atTop (𝓝 f) := by
  have h := lp.hasSum_single (p:=2) (by norm_num : (2:ENNReal) ≠ ∞) (dualFamilyLp E f)
  rw [HasSum,Metric.tendsto_nhds] at h
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [h ε hε] with s hs
  rw [dist_comm,dist_eq_norm]
  apply lt_of_le_of_lt (finiteDual_approx_norm E f s)
  rw [dist_comm,dist_eq_norm] at hs
  exact hs

theorem canonical_bidual_surjective :
    Function.Surjective (inclusionInDoubleDual ℝ (L2Sum E)) := by
  intro φ
  refine ⟨recover E φ,?_⟩
  ext f
  have hφ : Tendsto (fun s : Finset J => φ (finiteDual E s (dualFamily E f)))
      atTop (𝓝 (φ f)) := (φ.continuous.tendsto _).comp (finiteDual_tendsto E f)
  have hf : Tendsto (fun s : Finset J => (finiteDual E s (dualFamily E f)) (recover E φ))
      atTop (𝓝 (f (recover E φ))) :=
    ((ContinuousLinearMap.apply ℝ ℝ (recover E φ)).continuous.tendsto _).comp (finiteDual_tendsto E f)
  have heq (s : Finset J) : φ (finiteDual E s (dualFamily E f)) =
      (finiteDual E s (dualFamily E f)) (recover E φ) := by
    rw [finiteDual_apply,finiteDual,map_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [recover_apply,recoverCoord_eval]
  have hh : φ f = f (recover E φ) := tendsto_nhds_unique hφ (hf.congr (fun s => (heq s).symm))
  exact hh.symm

end
end FarmerJohnson.Bidual
#print axioms FarmerJohnson.Bidual.dualFamily_finiteDual
#print axioms FarmerJohnson.Bidual.dualFamily_sub
#print axioms FarmerJohnson.Bidual.finiteDual_approx_norm
#print axioms FarmerJohnson.Bidual.finiteDual_tendsto
#print axioms FarmerJohnson.Bidual.canonical_bidual_surjective
