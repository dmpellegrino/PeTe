import LPChunks.LayerEncoding

open scoped BigOperators

namespace PTGraphs
open Finset

variable {I J : Type*} [Fintype I]

/-- Tag new and previously clipped records separately. Unlike a paired
band, both contributions enter with a positive sign. -/
noncomputable def mergeValue :
    ProfiledRecord I J ⊕ ProfiledRecord I J → I → ℝ :=
  Sum.elim Prod.fst Prod.fst

noncomputable def mergeSupport
    (b : ProfiledRecord I J ⊕ ProfiledRecord I J) : Finset I := by
  classical
  exact univ.filter (fun i => mergeValue b i ≠ 0)

noncomputable def mergeDictionary
    (F G : I → Finset (ProfiledRecord I J))
    (theta : ℝ) (K D : ℕ) (i : I) :
    Finset (ProfiledRecord I J) := by
  classical
  letI : DecidableEq (ProfiledRecord I J) := Classical.decEq _
  exact (((range K).biUnion
    (layerCodes mergeSupport (fun j => (F j).disjSum (G j)) K D i)).image
    (decodeLayer mergeValue pairedBandProfile theta)).filter (fun r => r.2 ≠ 0)

theorem merge_dictionary_nonzero
    (F G : I → Finset (ProfiledRecord I J))
    (theta : ℝ) (K D : ℕ) (i : I) (r : ProfiledRecord I J)
    (hr : r ∈ mergeDictionary F G theta K D i) : r.2 ≠ 0 := by
  classical
  unfold mergeDictionary at hr
  exact (mem_filter.mp hr).2

/-- Merge actual new occurrences with the previous surviving records.
The dictionary is fixed independently of the family of occurrences. -/
theorem actual_rooted_merge {V : Type*} [DecidableEq V] [DecidableEq I]
    (A : Finset V) (lab : V → ProfiledRecord I J)
    (B : Finset (ProfiledRecord I J))
    (F G : I → Finset (ProfiledRecord I J))
    (theta : ℝ) (K D : ℕ) (hK : A.card + B.card ≤ K)
    (hDA : ∀ v ∈ A, (mergeSupport (Sum.inl (lab v))).card ≤ D)
    (hDB : ∀ r ∈ B, (mergeSupport (Sum.inr r)).card ≤ D)
    (hFA : ∀ v ∈ A, ∀ i, (lab v).1 i ≠ 0 → lab v ∈ F i)
    (hGB : ∀ r ∈ B, ∀ i, r.1 i ≠ 0 → r ∈ G i)
    (hnA : ∀ v ∈ A, (lab v).2 ≠ 0)
    (hnB : ∀ r ∈ B, r.2 ≠ 0) :
    ∃ R : Finset (ProfiledRecord I J),
      (∀ r ∈ R, ∃ i, r.1 i ≠ 0) ∧
      (∀ r ∈ R, ∀ s ∈ R, ∀ i, r.1 i ≠ 0 → s.1 i ≠ 0 → r = s) ∧
      (∀ i, (∑ r ∈ R, r.1 i) =
        clip theta ((∑ v ∈ A, (lab v).1 i) + ∑ r ∈ B, r.1 i)) ∧
      (∀ j, (∑ r ∈ R, r.2 j) ≤ (∑ v ∈ A, (lab v).2 j) + ∑ r ∈ B, r.2 j) ∧
      (∀ r ∈ R, r.2 ≠ 0) ∧
      (∀ r ∈ R, ∀ i, r.1 i ≠ 0 → r ∈ mergeDictionary F G theta K D i) := by
  classical
  letI : DecidableEq (ProfiledRecord I J) := Classical.decEq _
  let S := A.disjSum B
  let e : V ⊕ ProfiledRecord I J → ProfiledRecord I J ⊕ ProfiledRecord I J :=
    Sum.elim (Sum.inl ∘ lab) Sum.inr
  let H := fun i => (F i).disjSum (G i)
  have hk : S.card ≤ K := by simpa [S] using hK
  have hd : ∀ v ∈ S, (mergeSupport (e v)).card ≤ D := by
    intro v hv
    cases v with
    | inl a => exact hDA a (by simpa [S] using hv)
    | inr r => exact hDB r (by simpa [S] using hv)
  have hf : ∀ v ∈ S, ∀ i ∈ mergeSupport (e v), e v ∈ H i := by
    intro v hv i hi
    have hi' : mergeValue (e v) i ≠ 0 := (mem_filter.mp hi).2
    cases v with
    | inl a =>
      have ha : a ∈ A := by simpa [S] using hv
      have h := hFA a ha i (by simpa [e,mergeValue] using hi')
      simpa [H,e] using h
    | inr r =>
      have hr : r ∈ B := by simpa [S] using hv
      have h := hGB r hr i (by simpa [e,mergeValue] using hi')
      simpa [H,e] using h
  have hz : ∀ v ∈ S, ∀ i ∉ mergeSupport (e v), mergeValue (e v) i = 0 := by
    intro v _ i hi
    by_contra hn
    exact hi (mem_filter.mpr ⟨mem_univ _,hn⟩)
  obtain ⟨R,hn,hs,he,hp,hno,hroot⟩ :=
    rooted_profiled_clipping_step S mergeSupport H e mergeValue pairedBandProfile
      theta K D hk hd hf hz
  have hnon : ∀ r ∈ R, r.2 ≠ 0 := by
    apply hno
    intro v hv
    cases v with
    | inl a => exact hnA a (by simpa [S] using hv)
    | inr r => exact hnB r (by simpa [S] using hv)
  refine ⟨R,hn,hs,?_,?_,hnon,?_⟩
  · intro i
    rw [he i]
    congr 1
    change (∑ v ∈ A.disjSum B, mergeValue (e v) i) = _
    rw [← Finset.map_inl_disjUnion_map_inr, Finset.sum_disjUnion]
    rw [Finset.sum_map,Finset.sum_map]
    rfl
  · intro j
    refine (hp j).trans_eq ?_
    change (∑ v ∈ A.disjSum B, pairedBandProfile (e v) j) = _
    rw [← Finset.map_inl_disjUnion_map_inr, Finset.sum_disjUnion]
    rw [Finset.sum_map,Finset.sum_map]
    rfl
  · intro r hr i hi
    unfold mergeDictionary
    exact mem_filter.mpr ⟨hroot r hr i hi,hnon r hr⟩

variable [Fintype J]

/-- A merge step costs at most one doubling of the input layer costs.
Zero-profile decodings are removed, never charged as real records. -/
theorem merge_dictionary_mass
    (F G : I → Finset (ProfiledRecord I J))
    (theta : ℝ) (K D : ℕ) (W : J → ℝ)
    (hF : ∀ i, ∑ r ∈ F i, Real.exp (-layerCost W r.2) ≤ 1)
    (hG : ∀ i, ∑ r ∈ G i, Real.exp (-layerCost W r.2) ≤ 1)
    (hnF : ∀ i, ∀ r ∈ F i, r.2 ≠ 0)
    (hnG : ∀ i, ∀ r ∈ G i, r.2 ≠ 0)
    (hW : ∀ j, Real.log (2*(1+(K:ℝ)*((D:ℝ)+1))) ≤ W j)
    (i : I) :
    ∑ r ∈ mergeDictionary F G theta K D i,
      Real.exp (-layerCost (2 • W) r.2) ≤ 1 := by
  classical
  letI : DecidableEq (ProfiledRecord I J) := Classical.decEq _
  let H := fun i => (F i).disjSum (G i)
  let C : ℝ := 2*(1+(K:ℝ)*((D:ℝ)+1))
  have hC : 1 ≤ C := by
    unfold C
    nlinarith only [show 0 ≤ (K:ℝ)*((D:ℝ)+1) by positivity]
  have hm : ∀ j, ∑ r ∈ H j, Real.exp (-layerCost W (pairedBandProfile r)) ≤ 2 := by
    intro j
    change (∑ r ∈ (F j).disjSum (G j), Real.exp (-layerCost W (pairedBandProfile r))) ≤ 2
    rw [paired_input_mass]
    linarith only [hF j,hG j]
  have hnon : ∀ j, ∀ r ∈ H j, pairedBandProfile r ≠ 0 := by
    intro j r hr
    cases r with
    | inl r => exact hnF j r (by simpa [H] using hr)
    | inr r => exact hnG j r (by simpa [H] using hr)
  have hc : ∀ j, ∀ r ∈ H j, C ≤ Real.exp (layerCost W (pairedBandProfile r)) := by
    intro j r hr
    have hl := nonzero_layer_cost_lower W (pairedBandProfile r) (Real.log C)
      (Real.log_nonneg hC) hW (hnon j r hr)
    have he := Real.exp_le_exp.mpr hl
    rw [Real.exp_log (lt_of_lt_of_le zero_lt_one hC)] at he
    exact he
  letI : DecidableEq (J → ℕ) := Classical.decEq _
  unfold mergeDictionary
  refine (sum_le_sum_of_subset_of_nonneg (filter_subset (fun r : ProfiledRecord I J => r.2 ≠ 0) _)
    (fun _ _ _ => (Real.exp_pos _).le)).trans ?_
  exact decoded_layer_mass mergeSupport H K D mergeValue pairedBandProfile theta W hm hc i

#print axioms merge_dictionary_nonzero
#print axioms actual_rooted_merge
#print axioms merge_dictionary_mass

end PTGraphs

