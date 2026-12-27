import LPChunks.RootedClippingMerge

open scoped BigOperators

namespace PTGraphs
open Finset
variable {I J : Type*} [Fintype I] [Fintype J]

/-- The recursion follows precisely the successive clipping thresholds.
The fixed input dictionaries, not the test, determine every output dictionary. -/
noncomputable def rootedLayerDictionary
    (F : ℕ → I → Finset (ProfiledRecord I J)) (theta : ℕ → ℝ)
    (K D : ℕ) : ℕ → I → Finset (ProfiledRecord I J)
  | 0 => fun _ => ∅
  | k+1 => mergeDictionary (F k) (rootedLayerDictionary F theta K D k)
      (theta k) K D

noncomputable def rootedLayerWeight (W : J → ℝ) : ℕ → J → ℝ
  | 0 => W
  | k+1 => 2 • rootedLayerWeight W k

omit [Fintype J] in
theorem rooted_layer_weight_le (W : J → ℝ) (hW : ∀ j, 0 ≤ W j)
    (k : ℕ) (j : J) : W j ≤ rootedLayerWeight W k j := by
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    simp only [rootedLayerWeight, Pi.smul_apply, smul_eq_mul, two_nsmul]
    linarith [hW j]

omit [Fintype I] in
theorem rooted_layer_mass_mono (A : Finset (ProfiledRecord I J))
    (W W' : J → ℝ) (h : ∀ j, W j ≤ W' j) :
    ∑ r ∈ A, Real.exp (-layerCost W' r.2) ≤
      ∑ r ∈ A, Real.exp (-layerCost W r.2) := by
  apply sum_le_sum
  intro r _
  apply Real.exp_le_exp.mpr
  apply neg_le_neg
  unfold layerCost
  exact sum_le_sum (fun j _ => mul_le_mul_of_nonneg_left (h j) (Nat.cast_nonneg _))

omit [Fintype J] in
theorem rooted_layer_dictionary_nonzero
    (F : ℕ → I → Finset (ProfiledRecord I J)) (theta : ℕ → ℝ)
    (K D k : ℕ) (i : I) (r : ProfiledRecord I J)
    (hr : r ∈ rootedLayerDictionary F theta K D k i) : r.2 ≠ 0 := by
  cases k with
  | zero => simp [rootedLayerDictionary] at hr
  | succ k =>
    exact merge_dictionary_nonzero _ _ _ _ _ _ _ hr

/-- Every nonzero natural profile pays for at least one occurrence. -/
theorem nonzero_profiles_card_nat {V : Type*} (A : Finset V)
    (nu : V → J → ℕ) (hn : ∀ v ∈ A, nu v ≠ 0) :
    A.card ≤ ∑ j, ∑ v ∈ A, nu v j := by
  classical
  rw [Finset.sum_comm]
  calc
    A.card = ∑ _v ∈ A, (1:ℕ) := by simp
    _ ≤ ∑ v ∈ A, ∑ j, nu v j := by
      apply sum_le_sum
      intro v hv
      have hex : ∃ j, nu v j ≠ 0 := by
        by_contra h
        apply hn v hv
        funext j
        exact not_ne_iff.mp (fun hj => h ⟨j,hj⟩)
      obtain ⟨j,hj⟩ := hex
      exact (Nat.one_le_iff_ne_zero.mpr hj).trans
        (single_le_sum (fun k _ => Nat.zero_le (nu v k)) (mem_univ j))

#print axioms rooted_layer_weight_le
#print axioms rooted_layer_mass_mono
#print axioms rooted_layer_dictionary_nonzero
#print axioms nonzero_profiles_card_nat

end PTGraphs

