import FarmerJohnson.CKExpansionUnion

/-! Nonzero expansion-witness profiles must be balanced across the four
base vertices. This is the feasibility part of the asymptotic reduction. -/
open scoped BigOperators
namespace FarmerJohnson.CK
noncomputable section
variable {n : ℕ}

theorem liftSlice_card_sum (A : Finset (LiftFiber n)) :
    (∑ i : Fin 4, (liftSlice A i).card) = A.card := by
  classical
  have he (i : Fin 4) :
      (A.filter (fun x => x.1 = i)) =
        (liftSlice A i).map ⟨fun j => (i,j),fun _ _ h => congrArg Prod.snd h⟩ := by
    ext x
    rcases x with ⟨j,k⟩
    simp [liftSlice,Prod.ext_iff,eq_comm]
    intro h; subst j; rfl
  calc
    _ = ∑ i : Fin 4, (A.filter (fun x => x.1 = i)).card := by simp_rw [he,Finset.card_map]
    _ = A.card := by
      symm
      exact Finset.card_eq_sum_card_fiberwise (fun _ _ => Finset.mem_univ _)

theorem liftSlice_subset {A B : Finset (LiftFiber n)} (h : A ⊆ B) (i : Fin 4) :
    liftSlice A i ⊆ liftSlice B i := fun _ hj =>
  (mem_liftSlice B i _).mpr (h ((mem_liftSlice A i _).mp hj))

def witnessPairWeight (A B : Finset (LiftFiber n)) : ℝ :=
  ∏ e : K4Edge, ((edgeTargetSlice A B e).card.choose (edgeSourceSlice A e).card : ℝ) /
    n.choose (edgeSourceSlice A e).card

theorem source_le_target_of_nonzero_weight (A B : Finset (LiftFiber n))
    (h : witnessPairWeight A B ≠ 0) (e : K4Edge) :
    (edgeSourceSlice A e).card ≤ (edgeTargetSlice A B e).card := by
  by_contra! hn
  apply h
  unfold witnessPairWeight
  apply Finset.prod_eq_zero (Finset.mem_univ e)
  rw [Nat.choose_eq_zero_of_lt hn,Nat.cast_zero,zero_div]

theorem profile_le_of_nonzero_weight (A B : Finset (LiftFiber n)) (hAB : A ⊆ B)
    (h : witnessPairWeight A B ≠ 0) (i j : Fin 4) :
    (liftSlice A i).card ≤ (liftSlice B j).card := by
  rcases lt_trichotomy i j with hij | hij | hij
  · let e : K4Edge := ⟨(i,j),hij⟩
    have H := source_le_target_of_nonzero_weight A B h e
    by_cases hf : (liftSlice A j).card ≤ (liftSlice A i).card
    · simpa only [edgeSourceSlice,edgeTargetSlice,selectForward,e,hf,if_true] using H
    · exact (le_of_not_ge hf).trans (Finset.card_le_card (liftSlice_subset hAB j))
  · subst j
    exact Finset.card_le_card (liftSlice_subset hAB i)
  · let e : K4Edge := ⟨(j,i),hij⟩
    have H := source_le_target_of_nonzero_weight A B h e
    by_cases hf : (liftSlice A i).card ≤ (liftSlice A j).card
    · exact hf.trans (Finset.card_le_card (liftSlice_subset hAB j))
    · simpa only [edgeSourceSlice,edgeTargetSlice,selectForward,e,hf,if_false] using H

theorem four_slice_le_card_of_nonzero_weight (A B : Finset (LiftFiber n)) (hAB : A ⊆ B)
    (h : witnessPairWeight A B ≠ 0) (i : Fin 4) : 4 * (liftSlice A i).card ≤ B.card := by
  calc
    _ = ∑ j : Fin 4, (liftSlice A i).card := by simp
    _ ≤ ∑ j : Fin 4, (liftSlice B j).card :=
      Finset.sum_le_sum (fun j _ => profile_le_of_nonzero_weight A B hAB h i j)
    _ = _ := liftSlice_card_sum B

theorem profile_imbalance_le_excess (A B : Finset (LiftFiber n)) (hAB : A ⊆ B)
    (h : witnessPairWeight A B ≠ 0) (i j : Fin 4) :
    (liftSlice A i).card + A.card ≤ (liftSlice A j).card + B.card := by
  classical
  have hsum : ∑ k ∈ (Finset.univ.erase j), (liftSlice A k).card ≤
      ∑ k ∈ (Finset.univ.erase j), (liftSlice B k).card :=
    Finset.sum_le_sum (fun k _ => Finset.card_le_card (liftSlice_subset hAB k))
  have hA := Finset.sum_erase_add Finset.univ (fun k => (liftSlice A k).card) (Finset.mem_univ j)
  have hB := Finset.sum_erase_add Finset.univ (fun k => (liftSlice B k).card) (Finset.mem_univ j)
  rw [liftSlice_card_sum] at hA hB
  dsimp only at hA hB
  have hle := profile_le_of_nonzero_weight A B hAB h i j
  omega

theorem profile_imbalance_lt (A B : Finset (LiftFiber n)) (h : ℝ)
    (hsmall : SmallNeighborhoodPair h A B) (hn : witnessPairWeight A B ≠ 0) (i j : Fin 4) :
    |((liftSlice A i).card : ℝ) - (liftSlice A j).card| < h * A.card := by
  have h₁ : ((liftSlice A i).card : ℝ) + A.card ≤ (liftSlice A j).card + B.card := by
    exact_mod_cast profile_imbalance_le_excess A B hsmall.2.2.1 hn i j
  have h₂ : ((liftSlice A j).card : ℝ) + A.card ≤ (liftSlice A i).card + B.card := by
    exact_mod_cast profile_imbalance_le_excess A B hsmall.2.2.1 hn j i
  have hB := hsmall.2.2.2
  apply abs_lt.mpr
  constructor <;> linarith

def BalancedNeighborhoodPair (h : ℝ) (A B : Finset (LiftFiber n)) : Prop :=
  SmallNeighborhoodPair h A B ∧ ∀ i j : Fin 4, (liftSlice A i).card ≤ (liftSlice B j).card

instance (h : ℝ) (A B : Finset (LiftFiber n)) : Decidable (BalancedNeighborhoodPair h A B) :=
  Classical.propDecidable _

theorem stdK4_badExpansion_balanced_union_bound (h : ℝ) (n : ℕ) :
    finiteEventMass (fun ξ : K4Assignments n => ¬ stdK4Expanded ξ h) ≤
      ∑ z : Finset (LiftFiber n) × Finset (LiftFiber n),
        if BalancedNeighborhoodPair h z.1 z.2 then witnessPairWeight z.1 z.2 else 0 := by
  classical
  apply (stdK4_badExpansion_union_bound h n).trans
  apply Finset.sum_le_sum
  intro z _
  change (if SmallNeighborhoodPair h z.1 z.2 then witnessPairWeight z.1 z.2 else 0) ≤ _
  by_cases hsmall : SmallNeighborhoodPair h z.1 z.2
  · rw [if_pos hsmall]
    by_cases hbal : BalancedNeighborhoodPair h z.1 z.2
    · rw [if_pos hbal]
    · rw [if_neg hbal]
      have hz : witnessPairWeight z.1 z.2 = 0 := by
        by_contra hz
        exact hbal ⟨hsmall,profile_le_of_nonzero_weight z.1 z.2 hsmall.2.2.1 hz⟩
      rw [hz]
  · have hn : ¬ BalancedNeighborhoodPair h z.1 z.2 := fun H => hsmall H.1
    rw [if_neg hsmall,if_neg hn]

theorem liftSlice_excess_le_total (A B : Finset (LiftFiber n)) (hAB : A ⊆ B)
    (i : Fin 4) : (liftSlice B i).card + A.card ≤ (liftSlice A i).card + B.card := by
  classical
  have hsum : ∑ k ∈ (Finset.univ.erase i), (liftSlice A k).card ≤
      ∑ k ∈ (Finset.univ.erase i), (liftSlice B k).card :=
    Finset.sum_le_sum (fun k _ => Finset.card_le_card (liftSlice_subset hAB k))
  have hA := Finset.sum_erase_add Finset.univ (fun k => (liftSlice A k).card) (Finset.mem_univ i)
  have hB := Finset.sum_erase_add Finset.univ (fun k => (liftSlice B k).card) (Finset.mem_univ i)
  rw [liftSlice_card_sum] at hA hB
  dsimp only at hA hB
  omega

theorem exists_balanced_max_profile (h : ℝ) (A B : Finset (LiftFiber n))
    (hsmall : SmallNeighborhoodPair h A B) (hn : witnessPairWeight A B ≠ 0) :
    ∃ k d : ℕ, 0 < k ∧ k ≤ n ∧ d = (B \ A).card ∧
      (d : ℝ) < h * A.card ∧ A.card ≤ 4*k ∧ 4*k ≤ B.card ∧
      (∀ i : Fin 4, k-d ≤ (liftSlice A i).card ∧ (liftSlice A i).card ≤ k ∧
        k ≤ (liftSlice B i).card ∧ (liftSlice B i).card ≤ k+d) := by
  classical
  obtain ⟨j,_,hj⟩ := Finset.exists_max_image Finset.univ (fun i : Fin 4 => (liftSlice A i).card)
    Finset.univ_nonempty
  let k := (liftSlice A j).card
  let d := (B \ A).card
  have hk : ∀ i : Fin 4, (liftSlice A i).card ≤ k := fun i => hj i (Finset.mem_univ i)
  have hA : A.card ≤ 4*k := by
    rw [← liftSlice_card_sum A]
    calc
      _ ≤ ∑ _i : Fin 4, k := Finset.sum_le_sum (fun i _ => hk i)
      _ = _ := by simp
  have hkpos : 0 < k := by
    have := Finset.card_pos.mpr hsmall.1
    omega
  have hkn : k ≤ n := by
    dsimp [k]
    simpa only [Fintype.card_fin] using Finset.card_le_univ (liftSlice A j)
  have hd : d + A.card = B.card := Finset.card_sdiff_add_card_eq_card hsmall.2.2.1
  have hd' : (d : ℝ) + A.card = B.card := by exact_mod_cast hd
  have hBc := hsmall.2.2.2
  refine ⟨k,d,hkpos,hkn,rfl,by linarith,hA,
    four_slice_le_card_of_nonzero_weight A B hsmall.2.2.1 hn j,?_⟩
  intro i
  have hi := profile_imbalance_le_excess A B hsmall.2.2.1 hn j i
  have hB := liftSlice_excess_le_total A B hsmall.2.2.1 i
  have hki := hk i
  refine ⟨?_,hki,profile_le_of_nonzero_weight A B hsmall.2.2.1 hn j i,?_⟩
  · change k + A.card ≤ _ at hi
    omega
  · omega

end
end FarmerJohnson.CK
#print axioms FarmerJohnson.CK.liftSlice_card_sum
#print axioms FarmerJohnson.CK.liftSlice_subset
#print axioms FarmerJohnson.CK.source_le_target_of_nonzero_weight
#print axioms FarmerJohnson.CK.profile_le_of_nonzero_weight
#print axioms FarmerJohnson.CK.four_slice_le_card_of_nonzero_weight
#print axioms FarmerJohnson.CK.profile_imbalance_le_excess
#print axioms FarmerJohnson.CK.profile_imbalance_lt
#print axioms FarmerJohnson.CK.stdK4_badExpansion_balanced_union_bound

#print axioms FarmerJohnson.CK.liftSlice_excess_le_total
#print axioms FarmerJohnson.CK.exists_balanced_max_profile
