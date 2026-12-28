import RosWeightedEndpointInterpolate
open Finset
namespace RosWeighted
noncomputable section

/-- A greedy two-bin partition balances the weights to within their
maximum. This replaces the explicit parity split of ordered rows. -/
theorem endpoint_balanced_partition {I : Type} [DecidableEq I]
    (S : Finset I) (a : I → ℝ) (M : ℝ) (hM : 0 ≤ M)
    (ha : ∀ i ∈ S, 0 ≤ a i ∧ a i ≤ M) :
    ∃ U V : Finset I, Disjoint U V ∧ U∪V=S ∧
      |(∑ i∈ U, a i)-(∑ i∈ V, a i)| ≤ M := by
  induction S using Finset.induction_on with
  | empty => exact ⟨∅,∅,by simp,by simp,by simpa using hM⟩
  | @insert i S hi ih =>
    obtain ⟨U,V,hdis,hunion,hbal⟩ := ih (fun j hj => ha j (mem_insert_of_mem hj))
    have hiU : i∉ U := fun h => hi (hunion ▸ mem_union_left V h)
    have hiV : i∉ V := fun h => hi (hunion ▸ mem_union_right U h)
    have hai := ha i (mem_insert_self _ _)
    rcases le_total (∑ j∈ U, a j) (∑ j∈ V, a j) with h|h
    · refine ⟨insert i U,V,disjoint_insert_left.mpr ⟨hiV,hdis⟩,?_ ,?_⟩
      · rw [insert_union,hunion]
      · rw [sum_insert hiU]
        obtain ⟨h1,h2⟩ := abs_le.mp hbal
        exact abs_le.mpr ⟨by linarith [hai.1],by linarith [hai.2]⟩
    · refine ⟨U,insert i V,disjoint_insert_right.mpr ⟨hiU,hdis⟩,?_ ,?_⟩
      · rw [union_insert,hunion]
      · rw [sum_insert hiV]
        obtain ⟨h1,h2⟩ := abs_le.mp hbal
        exact abs_le.mpr ⟨by linarith [hai.2],by linarith [hai.1]⟩

theorem endpoint_remove_largest_bound {I : Type} [DecidableEq I]
    (S : Finset I) (a : I → ℝ) (i : I) (hi : i∈ S)
    (ha : ∀ j∈S, 0 ≤ a j ∧ a j ≤ a i) :
    ∃ U V : Finset I, Disjoint U V ∧ U∪V=S ∧
      ∑ j∈ S.erase i, a j ≤ 2*min (∑ j∈ U, a j) (∑ j∈ V, a j) := by
  obtain ⟨U,V,hdis,hunion,hbal⟩ := endpoint_balanced_partition S a (a i) (ha i hi).1 ha
  refine ⟨U,V,hdis,hunion,?_⟩
  have hsum := sum_union (f:=a) hdis
  rw [hunion] at hsum
  have hEr := sum_erase_add S a hi
  obtain ⟨h1,h2⟩ := abs_le.mp hbal
  rcases le_total (∑ j∈ U, a j) (∑ j∈ V, a j) with hh|hh
  · rw [min_eq_left hh]; linarith
  · rw [min_eq_right hh]; linarith

#print axioms endpoint_balanced_partition
#print axioms endpoint_remove_largest_bound
end
end RosWeighted
