import RosWeightedLayerCake
open Finset
namespace RosWeighted
noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I]

/-- All attained row levels with at least r entries at that level; zero
is included for the convention that unavailable ranks are zero. -/
def rankLevels (v : I → ℝ) (r : ℕ) : Finset ℝ :=
  insert 0 ((univ.filter fun i => r ≤ (univ.filter fun j => v i ≤ v j).card).image v)

def rankValue (v : I → ℝ) (r : ℕ) : ℝ :=
  (rankLevels v r).max' ⟨0,mem_insert_self _ _⟩

theorem rankValue_nonneg (v : I → ℝ) (r : ℕ) : 0 ≤ rankValue v r :=
  le_max' _ _ (mem_insert_self _ _)

theorem rankValue_hit (v : I → ℝ) (r : ℕ) (t : ℝ) (ht : 0 < t)
    (hle : t ≤ rankValue v r) : r ≤ (univ.filter fun j => t ≤ v j).card := by
  have hm := max'_mem (rankLevels v r) ⟨0,mem_insert_self _ _⟩
  change rankValue v r ∈ rankLevels v r at hm
  rcases mem_insert.mp hm with he | he
  · linarith
  · obtain ⟨i,hi,hiv⟩ := mem_image.mp he
    have hc := (mem_filter.mp hi).2
    apply hc.trans
    apply card_le_card
    intro j hj
    exact mem_filter.mpr ⟨mem_univ _, hle.trans (hiv ▸ (mem_filter.mp hj).2)⟩

theorem rankValue_ge_of_hit (v : I → ℝ) (r : ℕ) (hr : 0 < r) (t : ℝ)
    (hc : r ≤ (univ.filter fun j => t ≤ v j).card) : t ≤ rankValue v r := by
  classical
  let S := univ.filter fun j => t ≤ v j
  have hS : S.Nonempty := card_pos.mp (hr.trans_le hc)
  let T := S.image v
  have hT : T.Nonempty := hS.image _
  let x := T.min' hT
  have hx : x ∈ T := min'_mem _ _
  obtain ⟨i,hi,hiv⟩ := mem_image.mp hx
  have ht : t ≤ x := hiv ▸ (mem_filter.mp hi).2
  have hsub : S ⊆ univ.filter fun j => v i ≤ v j := by
    intro j hj
    have hj' : v j ∈ T := mem_image.mpr ⟨j,hj,rfl⟩
    exact mem_filter.mpr ⟨mem_univ _, hiv.symm ▸ min'_le T _ hj'⟩
  have hcard : r ≤ (univ.filter fun j => v i ≤ v j).card := hc.trans (card_le_card hsub)
  exact ht.trans (le_max' _ _ (mem_insert_of_mem (mem_image.mpr
    ⟨i,mem_filter.mpr ⟨mem_univ _,hcard⟩,hiv⟩)))

theorem rankValue_le_sum (v : I → ℝ) (hv : ∀ i, 0 ≤ v i) (r : ℕ) :
    rankValue v r ≤ ∑ i, v i := by
  have hm := max'_mem (rankLevels v r) ⟨0,mem_insert_self _ _⟩
  change rankValue v r ∈ rankLevels v r at hm
  rcases mem_insert.mp hm with he | he
  · rw [he]; exact sum_nonneg fun i _ => hv i
  · obtain ⟨i,hi,hiv⟩ := mem_image.mp he
    rw [← hiv]
    exact single_le_sum (fun j _ => hv j) (mem_univ i)

#print axioms rankValue_hit
#print axioms rankValue_ge_of_hit
end
end RosWeighted
