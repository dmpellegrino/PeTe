import RosWeightedRowLarge
open Finset
namespace RosWeighted
noncomputable section

/-- Every finite collection of nonnegative levels admits a nonnegative
increment representation using its nested upper level sets. -/
theorem threshold_decomposition (S : Finset ℝ) (hS : ∀ x ∈ S, 0 ≤ x) :
    ∃ c : ℝ → ℝ, (∀ t, 0 ≤ c t) ∧
      ∀ x ∈ S, x = ∑ t ∈ S, if t ≤ x then c t else 0 := by
  classical
  revert hS
  refine Finset.induction_on_max (p := fun S => (∀ x ∈ S, 0 ≤ x) →
    ∃ c : ℝ → ℝ, (∀ t, 0 ≤ c t) ∧ ∀ x ∈ S, x = ∑ t ∈ S, if t ≤ x then c t else 0) S ?_ ?_
  · intro hS
    exact ⟨fun _ => 0,fun _ => le_rfl,by simp⟩
  · intro a S ha ih hS
    have haS : a ∉ S := fun h => lt_irrefl _ (ha a h)
    have ha0 := hS a (mem_insert_self _ _)
    obtain ⟨c,hc,hrep⟩ := ih (fun x hx => hS x (mem_insert_of_mem hx))
    have hsum : ∑ t ∈ S, c t ≤ a := by
      by_cases hn : S.Nonempty
      · let b := S.max' hn
        have hb := max'_mem S hn
        have h := hrep b hb
        have he : (∑ t ∈ S, if t ≤ b then c t else 0) = ∑ t ∈ S, c t :=
          sum_congr rfl fun t ht => if_pos (le_max' S t ht)
        rw [he] at h
        rw [← h]
        exact (ha b hb).le
      · rw [Finset.not_nonempty_iff_eq_empty.mp hn,sum_empty]
        exact ha0
    let c' : ℝ → ℝ := fun t => if t = a then a-∑ u ∈ S,c u else c t
    refine ⟨c',fun t => ?_,?_⟩
    · dsimp [c']; split
      · exact sub_nonneg.mpr hsum
      · exact hc _
    · intro x hx
      rw [sum_insert haS]
      rcases mem_insert.mp hx with rfl | hx
      · have he : (∑ t ∈ S, if t ≤ x then c' t else 0) = ∑ t ∈ S,c t := by
          apply sum_congr rfl
          intro t ht
          simp [c', (ha t ht).le, (ha t ht).ne]
        rw [he]
        simp [c']
      · have hxa := ha x hx
        have he : (∑ t ∈ S, if t ≤ x then c' t else 0) = ∑ t ∈ S, if t ≤ x then c t else 0 := by
          apply sum_congr rfl
          intro t ht
          simp [c',(ha t ht).ne]
        rw [if_neg (not_le.mpr hxa),zero_add,he]
        exact hrep x hx

/-- Discrete layer cake for a nonnegative function on a finite sample space. -/
theorem finite_threshold_decomposition {X : Type} [Fintype X] (f : X → ℝ)
    (hf : ∀ x, 0 ≤ f x) :
    ∃ S : Finset ℝ, ∃ c : ℝ → ℝ, (∀ t, 0 ≤ c t) ∧
      ∀ x, f x = ∑ t ∈ S, if t ≤ f x then c t else 0 := by
  classical
  obtain ⟨c,hc,hr⟩ := threshold_decomposition (univ.image f) (fun x hx => by
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    exact hf i)
  exact ⟨univ.image f,c,hc,fun x => hr (f x) (mem_image.mpr ⟨x,mem_univ _,rfl⟩)⟩

#print axioms finite_threshold_decomposition
end
end RosWeighted
