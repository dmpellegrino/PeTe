import RosWeightedCopyChange
open Finset
namespace RosWeighted
noncomputable section

theorem decreasing_enumeration {D : Type} [Fintype D] [DecidableEq D] (w : D → ℝ) :
    ∃ e : Fin (Fintype.card D) ≃ D,
      ∀ i j, i ≤ j → w (e j) ≤ w (e i) := by
  classical
  let idx := Fintype.equivFin D
  let r : D → D → Prop := fun x y => w y < w x ∨ (w x = w y ∧ idx x ≤ idx y)
  letI : DecidableRel r := fun x y => Classical.propDecidable _
  letI : IsTrans D r := ⟨by
    intro x y z hxy hyz
    change w y < w x ∨ _ at hxy
    change w z < w y ∨ _ at hyz
    change w z < w x ∨ _
    rcases hxy with h | ⟨h,h'⟩ <;> rcases hyz with k | ⟨k,k'⟩
    · exact Or.inl (k.trans h)
    · exact Or.inl (k ▸ h)
    · exact Or.inl (h.symm ▸ k)
    · exact Or.inr ⟨h.trans k,h'.trans k'⟩⟩
  letI : IsAntisymm D r := ⟨by
    intro x y hxy hyx
    change w y < w x ∨ _ at hxy
    change w x < w y ∨ _ at hyx
    rcases hxy with h | ⟨h,h'⟩ <;> rcases hyx with k | ⟨k,k'⟩
    · linarith
    · linarith
    · linarith
    · exact idx.injective (le_antisymm h' k')⟩
  letI : IsTotal D r := ⟨by
    intro x y
    change (w y < w x ∨ _) ∨ (w x < w y ∨ _)
    rcases lt_trichotomy (w x) (w y) with h | h | h
    · exact Or.inr (Or.inl h)
    · rcases le_total (idx x) (idx y) with k | k
      · exact Or.inl (Or.inr ⟨h,k⟩)
      · exact Or.inr (Or.inr ⟨h.symm,k⟩)
    · exact Or.inl (Or.inl h)⟩
  let l := (univ : Finset D).sort r
  have hl : l.length = Fintype.card D := by simp [l]
  have hn : l.Nodup := sort_nodup _ _
  have hs : l.Sorted r := sort_sorted _ _
  let f : Fin (Fintype.card D) → D := fun i => l.get (Fin.cast hl.symm i)
  have hi : Function.Injective f := by
    intro a b h
    have hh := hn.get_inj_iff.mp h
    exact Fin.ext (congrArg (fun k : Fin l.length => k.val) hh)
  have hsur : Function.Surjective f := by
    intro d
    have hd : d ∈ l := by simp [l]
    obtain ⟨i,hi⟩ := List.mem_iff_get.mp hd
    exact ⟨Fin.cast hl i,by simpa [f] using hi⟩
  let e := Equiv.ofBijective f ⟨hi,hsur⟩
  refine ⟨e,?_⟩
  intro i j hij
  by_cases he : i=j
  · subst j; exact le_rfl
  have hlt : Fin.cast hl.symm i < Fin.cast hl.symm j := by exact lt_of_le_of_ne hij (fun h => he (Fin.ext (congrArg (fun k : Fin l.length => k.val) h)))
  have h := hs.rel_get_of_lt hlt
  change w (e j) < w (e i) ∨ _ at h
  rcases h with h | ⟨h,_⟩
  · exact h.le
  · exact h.ge

#print axioms decreasing_enumeration
end
end RosWeighted
