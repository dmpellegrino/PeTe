import LPChunks.RootedLayerBasics

open scoped BigOperators

namespace PTGraphs
open Finset
variable {I J : Type*} [Fintype I] [Fintype J]

/-- Only layers already processed can contribute to a decoded profile. -/
def ActiveProfile (P : J → Prop) (a : J → ℕ) : Prop :=
  ∀ j, a j ≠ 0 → P j

theorem active_profile_cost (W : J → ℝ) (a : J → ℕ)
    (P : J → Prop) (C : ℝ) (_hC : 0 ≤ C)
    (hW : ∀ j, 0 ≤ W j) (hP : ∀ j, P j → C ≤ W j)
    (ha : a ≠ 0) (hs : ActiveProfile P a) : C ≤ layerCost W a := by
  classical
  have hex : ∃ j, a j ≠ 0 := by
    by_contra hn
    apply ha
    funext j
    by_contra hj
    exact hn ⟨j,hj⟩
  obtain ⟨j,hj⟩ := hex
  have hj1 : (1:ℝ) ≤ (a j:ℝ) := by
    exact_mod_cast (Nat.one_le_iff_ne_zero.mpr hj)
  calc
    C ≤ W j := hP j (hs j hj)
    _ ≤ (a j:ℝ)*W j := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hj1 (hW j)
    _ ≤ layerCost W a := by
      unfold layerCost
      exact single_le_sum (fun k _ => mul_nonneg (Nat.cast_nonneg _) (hW k)) (mem_univ j)

/-- A merge is paid for by its actual input profiles, rather than by
requiring a common large weight on every layer. -/
theorem merge_dictionary_mass_charged
    (F G : I → Finset (ProfiledRecord I J))
    (theta : ℝ) (K D : ℕ) (W : J → ℝ)
    (hF : ∀ i, ∑ r ∈ F i, Real.exp (-layerCost W r.2) ≤ 1)
    (hG : ∀ i, ∑ r ∈ G i, Real.exp (-layerCost W r.2) ≤ 1)
    (hcF : ∀ i, ∀ r ∈ F i, 2*(1+(K:ℝ)*((D:ℝ)+1)) ≤ Real.exp (layerCost W r.2))
    (hcG : ∀ i, ∀ r ∈ G i, 2*(1+(K:ℝ)*((D:ℝ)+1)) ≤ Real.exp (layerCost W r.2))
    (i : I) :
    ∑ r ∈ mergeDictionary F G theta K D i,
      Real.exp (-layerCost (2 • W) r.2) ≤ 1 := by
  classical
  letI : DecidableEq (ProfiledRecord I J) := Classical.decEq _
  let H := fun i => (F i).disjSum (G i)
  have hm : ∀ j, ∑ r ∈ H j, Real.exp (-layerCost W (pairedBandProfile r)) ≤ 2 := by
    intro j
    change (∑ r ∈ (F j).disjSum (G j), Real.exp (-layerCost W (pairedBandProfile r))) ≤ 2
    rw [paired_input_mass]
    linarith only [hF j,hG j]
  have hc : ∀ j, ∀ r ∈ H j,
      2*(1+(K:ℝ)*((D:ℝ)+1)) ≤ Real.exp (layerCost W (pairedBandProfile r)) := by
    intro j r hr
    cases r with
    | inl r => exact hcF j r (by simpa [H] using hr)
    | inr r => exact hcG j r (by simpa [H] using hr)
  letI : DecidableEq (J → ℕ) := Classical.decEq _
  unfold mergeDictionary
  refine (sum_le_sum_of_subset_of_nonneg (filter_subset (fun r : ProfiledRecord I J => r.2 ≠ 0) _)
    (fun _ _ _ => (Real.exp_pos _).le)).trans ?_
  exact decoded_layer_mass mergeSupport H K D mergeValue pairedBandProfile theta W hm hc i

/-- The address cap changes with the clipping stage. The profile mask
is determined before the test and prevents fictitious shallow-layer
occurrences from entering a deeper dictionary. -/
noncomputable def variableRootedDictionary
    (F : ℕ → I → Finset (ProfiledRecord I J)) (theta : ℕ → ℝ)
    (K : ℕ) (D : ℕ → ℕ) (P : ℕ → J → Prop) :
    ℕ → I → Finset (ProfiledRecord I J)
  | 0 => fun _ => ∅
  | k+1 => fun i => by
      classical
      exact (mergeDictionary (F k) (variableRootedDictionary F theta K D P k)
        (theta k) K (D k) i).filter (fun r => ActiveProfile (P (k+1)) r.2)

omit [Fintype J] in
theorem variable_dictionary_profile
    (F : ℕ → I → Finset (ProfiledRecord I J)) (theta : ℕ → ℝ)
    (K : ℕ) (D : ℕ → ℕ) (P : ℕ → J → Prop)
    (k : ℕ) (i : I) (r : ProfiledRecord I J)
    (hr : r ∈ variableRootedDictionary F theta K D P k i) :
    r.2 ≠ 0 ∧ ActiveProfile (P k) r.2 := by
  classical
  cases k with
  | zero => simp [variableRootedDictionary] at hr
  | succ k =>
    rw [variableRootedDictionary] at hr
    obtain ⟨hm,hP⟩ := mem_filter.mp hr
    exact ⟨merge_dictionary_nonzero _ _ _ _ _ _ _ hm,hP⟩

/-- The variable-degree dictionaries have unit rooted exponential
mass. At stage k only weights of active layers must dominate the
price of that stage's intersection addresses. -/
theorem variable_dictionary_mass
    (F : ℕ → I → Finset (ProfiledRecord I J)) (theta : ℕ → ℝ)
    (K : ℕ) (D : ℕ → ℕ) (P : ℕ → J → Prop) (W : J → ℝ)
    (h0 : ∀ j, 0 ≤ W j)
    (hP : ∀ k j, P k j → P (k+1) j)
    (hW : ∀ k j, P (k+1) j → Real.log (2*(1+(K:ℝ)*((D k:ℝ)+1))) ≤ W j)
    (hF : ∀ k i, ∑ r ∈ F k i, Real.exp (-layerCost W r.2) ≤ 1)
    (hnF : ∀ k i, ∀ r ∈ F k i, r.2 ≠ 0 ∧ ActiveProfile (P (k+1)) r.2)
    (k : ℕ) :
    ∀ i, ∑ r ∈ variableRootedDictionary F theta K D P k i,
      Real.exp (-layerCost (rootedLayerWeight W k) r.2) ≤ 1 := by
  classical
  induction k with
  | zero => simp [variableRootedDictionary]
  | succ k ih =>
    intro i
    let V := rootedLayerWeight W k
    let G := variableRootedDictionary F theta K D P k
    let C : ℝ := 2*(1+(K:ℝ)*((D k:ℝ)+1))
    have hC : 1 ≤ C := by
      unfold C
      nlinarith only [show 0 ≤ (K:ℝ)*((D k:ℝ)+1) by positivity]
    have hpay (r : ProfiledRecord I J) (hr : r.2 ≠ 0)
        (ha : ActiveProfile (P (k+1)) r.2) :
        C ≤ Real.exp (layerCost V r.2) := by
      have h := active_profile_cost V r.2 (P (k+1)) (Real.log C)
        (Real.log_nonneg hC)
        (fun j => (h0 j).trans (rooted_layer_weight_le W h0 k j))
        (fun j hj => (hW k j hj).trans (rooted_layer_weight_le W h0 k j)) hr ha
      have hex := Real.exp_le_exp.mpr h
      rw [Real.exp_log (lt_of_lt_of_le zero_lt_one hC)] at hex
      exact hex
    have hFm : ∀ j, ∑ r ∈ F k j, Real.exp (-layerCost V r.2) ≤ 1 :=
      fun j => (rooted_layer_mass_mono (F k j) W V
        (rooted_layer_weight_le W h0 k)).trans (hF k j)
    have hFc : ∀ j, ∀ r ∈ F k j, C ≤ Real.exp (layerCost V r.2) := by
      intro j r hr
      exact hpay r (hnF k j r hr).1 (hnF k j r hr).2
    have hGc : ∀ j, ∀ r ∈ G j, C ≤ Real.exp (layerCost V r.2) := by
      intro j r hr
      obtain ⟨hn,ha⟩ := variable_dictionary_profile F theta K D P k j r hr
      exact hpay r hn (fun t ht => hP k t (ha t ht))
    change ∑ r ∈ (mergeDictionary (F k) G (theta k) K (D k) i).filter
      (fun r => ActiveProfile (P (k+1)) r.2),
      Real.exp (-layerCost (2 • V) r.2) ≤ 1
    exact (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      (fun _ _ _ => (Real.exp_pos _).le)).trans
      (merge_dictionary_mass_charged (F k) G (theta k) K (D k) V hFm ih hFc hGc i)

noncomputable def accumulatedSupport (A : ℕ → I → ℝ) (theta : ℕ → ℝ) (k : ℕ) :
    Finset I := by
  classical
  exact univ.filter (fun i => accumulated A theta k i ≠ 0)

/-- The actual clipping construction lies in the variable-degree
dictionaries. Previous clipped supports, not unprocessed deep
neighbourhoods, determine the address cap at the next merge. -/
theorem actual_variable_clipping {V : Type*} [DecidableEq V] [DecidableEq I]
    (A : ℕ → Finset V) (lab : ℕ → V → ProfiledRecord I J)
    (F : ℕ → I → Finset (ProfiledRecord I J)) (theta : ℕ → ℝ)
    (K : ℕ) (D : ℕ → ℕ) (P : ℕ → J → Prop) (n : ℕ)
    (hP : ∀ k j, P k j → P (k+1) j)
    (hinput : ∀ k < n, ∀ v ∈ A k, (lab k v).2 ≠ 0 ∧ ActiveProfile (P (k+1)) (lab k v).2)
    (hnew : ∀ k < n, ∀ v ∈ A k, (mergeSupport (Sum.inl (lab k v))).card ≤ D k)
    (hold : ∀ k < n,
      (accumulatedSupport (fun t i => ∑ v ∈ A t, (lab t v).1 i) theta k).card ≤ D k)
    (hcover : ∀ k < n, ∀ v ∈ A k, ∀ i, (lab k v).1 i ≠ 0 → lab k v ∈ F k i)
    (hbudget : (∑ j, ∑ k ∈ range n, ∑ v ∈ A k, (lab k v).2 j) ≤ K) :
    ∃ R : Finset (ProfiledRecord I J),
      (∀ r ∈ R, ∃ i, r.1 i ≠ 0) ∧
      (∀ r ∈ R, ∀ s ∈ R, ∀ i, r.1 i ≠ 0 → s.1 i ≠ 0 → r = s) ∧
      (∀ i, (∑ r ∈ R, r.1 i) = accumulated
        (fun k i => ∑ v ∈ A k, (lab k v).1 i) theta n i) ∧
      (∀ j, (∑ r ∈ R, r.2 j) ≤ ∑ k ∈ range n, ∑ v ∈ A k, (lab k v).2 j) ∧
      (∀ r ∈ R, r.2 ≠ 0 ∧ ActiveProfile (P n) r.2) ∧
      (∀ r ∈ R, ∀ i, r.1 i ≠ 0 → r ∈ variableRootedDictionary F theta K D P n i) := by
  classical
  induction n with
  | zero =>
    refine ⟨∅,by simp,by simp,?_,by simp,by simp,by simp⟩
    intro i
    simp [accumulated]
  | succ n ih =>
    have hbtotal : (∑ j, ∑ k ∈ range n, ∑ v ∈ A k, (lab k v).2 j) +
        (∑ j, ∑ v ∈ A n, (lab n v).2 j) ≤ K := by
      simpa only [sum_range_succ,sum_add_distrib] using hbudget
    have hbprev : (∑ j, ∑ k ∈ range n, ∑ v ∈ A k, (lab k v).2 j) ≤ K := by omega
    obtain ⟨B,hnB,hdB,hsB,hpB,hnoB,hrootB⟩ :=
      ih (fun k hk => hinput k (by omega)) (fun k hk => hnew k (by omega))
        (fun k hk => hold k (by omega)) (fun k hk => hcover k (by omega)) hbprev
    have hin (v : V) (hv : v ∈ A n) := hinput n (Nat.lt_succ_self n) v hv
    have hcA : (A n).card ≤ ∑ j, ∑ v ∈ A n, (lab n v).2 j :=
      nonzero_profiles_card_nat (A n) (fun v => (lab n v).2)
        (fun v hv => (hin v hv).1)
    have hcB : B.card ≤ ∑ j, ∑ k ∈ range n, ∑ v ∈ A k, (lab k v).2 j :=
      (nonzero_profiles_card_nat B Prod.snd (fun r hr => (hnoB r hr).1)).trans
        (sum_le_sum (fun j _ => hpB j))
    have hc : (A n).card + B.card ≤ K :=
      (Nat.add_le_add hcA hcB).trans (by simpa only [add_comm] using hbtotal)
    have hDB : ∀ r ∈ B, (mergeSupport (Sum.inr r)).card ≤ D n := by
      intro r hr
      refine (card_le_card (show mergeSupport (Sum.inr r) ⊆
        accumulatedSupport (fun t i => ∑ v ∈ A t, (lab t v).1 i) theta n from ?_)).trans
        (hold n (Nat.lt_succ_self n))
      intro i hi
      have hn : r.1 i ≠ 0 := (mem_filter.mp hi).2
      have hs : (∑ s ∈ B, s.1 i) = r.1 i := by
        apply sum_eq_single_of_mem r hr
        intro s hs hsr
        apply Classical.byContradiction
        intro hsi
        exact hsr (hdB s hs r hr i hsi hn)
      unfold accumulatedSupport
      exact mem_filter.mpr ⟨mem_univ _, by rw [← hsB i,hs]; exact hn⟩
    obtain ⟨R,hn,hd,he,hp,hno,hroot⟩ :=
      actual_rooted_merge (A n) (lab n) B (F n)
        (variableRootedDictionary F theta K D P n) (theta n) K (D n) hc
        (hnew n (Nat.lt_succ_self n)) hDB (hcover n (Nat.lt_succ_self n))
        hrootB (fun v hv => (hin v hv).1) (fun r hr => (hnoB r hr).1)
    have hactive : ∀ r ∈ R, ActiveProfile (P (n+1)) r.2 := by
      intro r hr j hj
      apply Classical.byContradiction
      intro hbad
      have ha : (∑ v ∈ A n, (lab n v).2 j) = 0 := by
        apply sum_eq_zero
        intro v hv
        apply Classical.byContradiction
        intro hne
        exact hbad ((hin v hv).2 j hne)
      have hb : (∑ s ∈ B, s.2 j) = 0 := by
        apply sum_eq_zero
        intro s hs
        apply Classical.byContradiction
        intro hne
        exact hbad (hP n j ((hnoB s hs).2 j hne))
      have hz := hp j
      rw [ha,hb,add_zero] at hz
      have hz' := (single_le_sum (fun s _ => Nat.zero_le (s.2 j)) hr).trans hz
      omega
    refine ⟨R,hn,hd,?_,?_,fun r hr => ⟨hno r hr,hactive r hr⟩,?_⟩
    · intro i
      rw [he i,hsB i]; rfl
    · intro j
      rw [sum_range_succ,add_comm]
      exact (hp j).trans (Nat.add_le_add_left (hpB j) _)
    · intro r hr i hi
      rw [variableRootedDictionary]
      exact mem_filter.mpr ⟨hroot r hr i hi,hactive r hr⟩

#print axioms active_profile_cost
#print axioms merge_dictionary_mass_charged
#print axioms variable_dictionary_profile
#print axioms variable_dictionary_mass
#print axioms actual_variable_clipping

end PTGraphs

