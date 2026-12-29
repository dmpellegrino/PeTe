import PairNormalD
namespace TypicalBH
open MeasureTheory Set

theorem levyD {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (M : ℕ) (A : ℕ → Set Ω) (B : Set Ω) (ha : ∀ j, MeasurableSet (A j))
    (hb : MeasurableSet B) (R : ℕ → Ω → Ω) (hr : ∀ j, MeasurePreserving (R j) μ μ)
    (hi : ∀ j k, k ≤ j → ∀ a, R j a ∈ A k ↔ a ∈ A k)
    (hc : ∀ j, j ≤ M → ∀ a ∈ A j, a ∈ B ∨ R j a ∈ B) :
    μ.real {a | ∃ j, j ≤ M ∧ a ∈ A j} ≤ 2*μ.real B := by
  classical
  let C := fun j : ℕ => (A j \ ⋃ k < j, A k) ∩ B
  have hC (j) : MeasurableSet (C j) :=
    ((ha j).diff (MeasurableSet.iUnion fun k => MeasurableSet.iUnion fun _ => ha k)).inter hb
  let I := Finset.range (M+1)
  have hd : Set.PairwiseDisjoint (↑I) C := by
    intro i _ j _ hij
    apply Set.disjoint_left.mpr
    intro a h1 h2
    rcases lt_or_gt_of_ne hij with h | h
    · exact h2.1.2 (mem_iUnion₂.mpr ⟨i,h,h1.1.1⟩)
    · exact h1.1.2 (mem_iUnion₂.mpr ⟨j,h,h2.1.1⟩)
  let D := fun j => R j ⁻¹' C j
  have hD : μ.real (⋃ j ∈ I, D j) ≤ μ.real B := by
    refine (measureReal_biUnion_finset_le I D).trans ?_
    have he (j) : μ.real (D j) = μ.real (C j) := by
      unfold D Measure.real
      rw [← Measure.map_apply (hr j).measurable (hC j), (hr j).map_eq]
    simp_rw [he]
    rw [← measureReal_biUnion_finset hd (fun j _ => hC j)]
    exact measureReal_mono (iUnion₂_subset fun _ _ => inter_subset_right)
  have hs : {a | ∃ j, j ≤ M ∧ a ∈ A j} ⊆ B ∪ ⋃ j ∈ I, D j := by
    intro a ha'
    change ∃ j, j ≤ M ∧ a ∈ A j at ha'
    let j := Nat.find ha'
    obtain ⟨hj,hja⟩ := Nat.find_spec ha'
    rcases hc j hj a hja with hb' | hb'
    · exact Or.inl hb'
    right
    refine mem_iUnion₂.mpr ⟨j, Finset.mem_range.mpr (Nat.lt_succ_of_le hj), ?_⟩
    refine ⟨⟨(hi j j le_rfl a).mpr hja, ?_⟩, hb'⟩
    intro h
    obtain ⟨k,hk,hka⟩ := mem_iUnion₂.mp h
    exact Nat.find_min ha' hk ⟨hk.le.trans hj, (hi j k hk.le a).mp hka⟩
  refine (measureReal_mono hs).trans ((measureReal_union_le _ _).trans ?_)
  linarith
#print axioms levyD
end TypicalBH
