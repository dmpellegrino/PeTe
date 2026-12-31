import RosWeightedIncidenceCut
open Finset
namespace RosWeighted

variable {J : ℕ} {l : Fin J → ℕ}

def tailTarget (k : ℕ) (A : (j : Fin J) → Finset (Fin (l j))) (j : Fin J) :
    Finset (Fin (l j)) := if j.val < k then ∅ else A j

noncomputable def targetDensity (A : (j : Fin J) → Finset (Fin (l j))) : ℝ :=
  ∑ j, ((A j).card : ℝ) / l j

def targetSize (A : (j : Fin J) → Finset (Fin (l j))) : ℕ :=
  ∑ j, (A j).card

theorem tailTarget_subset (k : ℕ) (A : (j : Fin J) → Finset (Fin (l j))) (j : Fin J) :
    tailTarget k A j ⊆ A j := by
  by_cases hj : j.val < k <;> simp [tailTarget,hj]

theorem targetDensity_nonneg (A : (j : Fin J) → Finset (Fin (l j))) :
    0 ≤ targetDensity A := by unfold targetDensity; positivity

theorem tailTarget_density_le (k : ℕ) (A : (j : Fin J) → Finset (Fin (l j))) :
    targetDensity (tailTarget k A) ≤ targetDensity A := by
  apply sum_le_sum
  intro j hj
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact_mod_cast card_le_card (tailTarget_subset k A j)

theorem targetSize_budget (A : (j : Fin J) → Finset (Fin (l j))) (M : ℕ)
    (hL : ∑ j, l j ≤ M) : targetSize A ≤ M := by
  apply LE.le.trans _ hL
  apply sum_le_sum
  intro j hj
  simpa only [Fintype.card_fin] using card_le_univ (A j)

/-- There are at most k head indices, even if J < k. -/
theorem head_count (S : Finset (Fin J)) (k : ℕ) :
    (S.filter fun j => j.val < k).card ≤ k := by
  have h := card_le_card_of_injOn (s := S.filter fun j => j.val < k) (t := range k) Fin.val
    (fun j hj => mem_range.mpr (mem_filter.mp hj).2)
    (fun _ _ _ _ h => Fin.ext h)
  simpa only [card_range] using h

theorem tail_hits {M : ℕ} (q : (j : Fin J) → Fin M → Fin (l j))
    (A : (j : Fin J) → Finset (Fin (l j))) (π : Fin J → Equiv.Perm (Fin M))
    (k : ℕ) (s : Fin M)
    (h : 2*k ≤ (hitLists (fun j => liftedTarget (q j) (A j)) π s).card) :
    k ≤ (hitLists (fun j => liftedTarget (q j) (tailTarget k A j)) π s).card := by
  let S := hitLists (fun j => liftedTarget (q j) (A j)) π s
  have htail : hitLists (fun j => liftedTarget (q j) (tailTarget k A j)) π s =
      S.filter (fun j => ¬ j.val < k) := by
    ext j
    by_cases hj : j.val < k
    · simp [S,hitLists,liftedTarget,tailTarget,hj]
    · simp [S,hitLists,liftedTarget,tailTarget,hj, Nat.le_of_not_gt hj]
  have hpart := card_union_le (S.filter fun j => j.val < k) (S.filter fun j => ¬ j.val < k)
  rw [filter_union_filter_neg_eq] at hpart
  have hh := head_count S k
  rw [htail]
  change 2*k ≤ S.card at h
  omega

/-- If h rows each have at least 2k hits, then h rows have at least k
hits after deleting the first k lists. -/
theorem manyRows_tail {M : ℕ} [Nonempty (Fin M)] (q : (j : Fin J) → Fin M → Fin (l j))
    (A : (j : Fin J) → Finset (Fin (l j))) (π : Fin J → Equiv.Perm (Fin M))
    (k h : ℕ)
    (he : π ∈ manyRowsEvent (fun j => liftedTarget (q j) (A j)) (2*k) h) :
    π ∈ manyRowsEvent (fun j => liftedTarget (q j) (tailTarget k A j)) k h := by
  rw [mem_manyRowsEvent] at he ⊢
  apply he.trans
  apply card_le_card
  intro s hs
  exact mem_filter.mpr ⟨mem_univ _, tail_hits q A π k s (mem_filter.mp hs).2⟩

#print axioms manyRows_tail
end RosWeighted
