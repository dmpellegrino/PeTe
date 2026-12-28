import FarmerJohnson.CKHypergeometric
import Mathlib.Data.Fintype.BigOperators

/-! A finite union bound for bad K₄-lift expansion. For each possible
small witness A and closed neighborhood B, independent permutations must
send each selected source slice into the corresponding target slice. -/
open scoped BigOperators
namespace FarmerJohnson.CK
noncomputable section

theorem finiteEventMass_pi_events
    {I V : Type*} [Fintype I] [DecidableEq I] [Fintype V]
    (P : I → V → Prop) :
    finiteEventMass (fun f : I → V => ∀ i, P i (f i)) = ∏ i, finiteEventMass (P i) := by
  classical
  let e : {f : I → V // ∀ i, P i (f i)} ≃ (∀ i, {v : V // P i v}) :=
    { toFun := fun f i => ⟨f.val i,f.property i⟩
      invFun := fun f => ⟨fun i => (f i).val,fun i => (f i).property⟩
      left_inv := by intro f; rfl
      right_inv := by intro f; rfl }
  rw [finiteEventMass_card_subtype,Fintype.card_congr e,Fintype.card_pi,Fintype.card_pi]
  simp_rw [finiteEventMass_card_subtype,Nat.cast_prod]
  rw [Finset.prod_div_distrib]

theorem finiteEventMass_false {U : Type*} [Fintype U] :
    finiteEventMass (fun _ : U => False) = 0 := by
  classical
  unfold finiteEventMass
  have he : @Finset.filter U (fun _ => False) (fun _ => Classical.propDecidable _) Finset.univ = ∅ := by
    ext u; simp
  rw [he,Finset.card_empty,Nat.cast_zero,zero_div]

variable {n : ℕ}

theorem stdK4Adj_symm (ξ : K4Assignments n) {a b : LiftFiber n} (h : stdK4Adj ξ a b) :
    stdK4Adj ξ b a := by
  refine ⟨h.1.symm,?_⟩
  rw [stdK4Perm_inverse _ _ _ h.1,← h.2,Equiv.symm_apply_apply]

theorem outsideNbrs_card_le_boundary (ξ : K4Assignments n) (A : Finset (LiftFiber n)) :
    (outsideNbrs (stdK4Adj ξ) A).card ≤ boundaryCount (stdK4Adj ξ) A := by
  classical
  unfold boundaryCount
  calc
    _ = ∑ v ∈ outsideNbrs (stdK4Adj ξ) A, (1:ℕ) := by simp
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro v hv
      have hOut : v ∈ closedNbrs (stdK4Adj ξ) A ∧ v ∉ A := by
        unfold outsideNbrs at hv
        exact @Finset.mem_sdiff _ (Classical.decEq _) _ _ _ |>.mp hv
      rcases (mem_closedNbrs _ _ _).mp hOut.1 with hin|⟨u,hu,hvu⟩
      · exact (hOut.2 hin).elim
      · exact Finset.card_pos.mpr ⟨u,Finset.mem_filter.mpr ⟨hu,hvu⟩⟩

def liftSlice (A : Finset (LiftFiber n)) (i : Fin 4) : Finset (Fin n) :=
  Finset.univ.filter (fun j => (i,j) ∈ A)

theorem mem_liftSlice (A : Finset (LiftFiber n)) (i : Fin 4) (j : Fin n) :
    j ∈ liftSlice A i ↔ (i,j) ∈ A := by simp [liftSlice]

theorem liftSlice_map_subset_closedNbrs (ξ : K4Assignments n) (A : Finset (LiftFiber n))
    (i j : Fin 4) (h : i ≠ j) :
    (liftSlice A i).map (stdK4Perm ξ i j).toEmbedding ⊆ liftSlice (closedNbrs (stdK4Adj ξ) A) j := by
  intro b hb
  obtain ⟨a,ha,rfl⟩ := Finset.mem_map.mp hb
  apply (mem_liftSlice _ _ _).mpr
  apply (mem_closedNbrs _ _ _).mpr
  exact Or.inr ⟨(i,a),(mem_liftSlice _ _ _).mp ha,
    stdK4Adj_symm ξ (show stdK4Adj ξ (i,a) (j,(stdK4Perm ξ i j) a) from ⟨h,rfl⟩)⟩

def selectForward (A : Finset (LiftFiber n)) (e : K4Edge) : Prop :=
  (liftSlice A e.val.2).card ≤ (liftSlice A e.val.1).card

instance (A : Finset (LiftFiber n)) (e : K4Edge) : Decidable (selectForward A e) :=
  inferInstanceAs (Decidable (_ ≤ _))

def edgeSourceSlice (A : Finset (LiftFiber n)) (e : K4Edge) : Finset (Fin n) :=
  if selectForward A e then liftSlice A e.val.1 else liftSlice A e.val.2

def edgeTargetSlice (A B : Finset (LiftFiber n)) (e : K4Edge) : Finset (Fin n) :=
  if selectForward A e then liftSlice B e.val.2 else liftSlice B e.val.1

def selectPerm (A : Finset (LiftFiber n)) (e : K4Edge) :
    Equiv.Perm (Fin n) ≃ Equiv.Perm (Fin n) where
  toFun σ := if selectForward A e then σ else σ.symm
  invFun σ := if selectForward A e then σ else σ.symm
  left_inv σ := by by_cases h : selectForward A e <;> simp [h]
  right_inv σ := by by_cases h : selectForward A e <;> simp [h]

def witnessEdgeEvent (A B : Finset (LiftFiber n)) (e : K4Edge) (σ : Equiv.Perm (Fin n)) : Prop :=
  (edgeSourceSlice A e).map (selectPerm A e σ).toEmbedding ⊆ edgeTargetSlice A B e

theorem witnessEdgeEvent_of_closedNbrs (ξ : K4Assignments n) (A : Finset (LiftFiber n))
    (e : K4Edge) : witnessEdgeEvent A (closedNbrs (stdK4Adj ξ) A) e (ξ e) := by
  unfold witnessEdgeEvent edgeSourceSlice edgeTargetSlice
  by_cases h : selectForward A e
  · simp only [h,if_true,selectPerm,Equiv.coe_fn_mk]
    have hs := liftSlice_map_subset_closedNbrs ξ A e.val.1 e.val.2 e.property.ne
    simpa only [stdK4Perm,dif_pos e.property] using hs
  · simp only [h,if_false,selectPerm,Equiv.coe_fn_mk]
    have hs := liftSlice_map_subset_closedNbrs ξ A e.val.2 e.val.1 e.property.ne'
    simpa only [stdK4Perm,dif_neg (not_lt_of_gt e.property),dif_pos e.property] using hs

theorem witnessEdgeEvent_mass (A B : Finset (LiftFiber n)) (e : K4Edge) :
    finiteEventMass (witnessEdgeEvent A B e) =
      ((edgeTargetSlice A B e).card.choose (edgeSourceSlice A e).card : ℝ) /
        n.choose (edgeSourceSlice A e).card := by
  unfold witnessEdgeEvent
  calc
    _ = finiteEventMass (fun σ : Equiv.Perm (Fin n) =>
      (edgeSourceSlice A e).map σ.toEmbedding ⊆ edgeTargetSlice A B e) :=
        finiteEventMass_equiv (selectPerm A e) _
    _ = _ := by rw [permutation_subset_mass,Fintype.card_fin]

theorem witnessAllEdgeEvent_mass (A B : Finset (LiftFiber n)) :
    finiteEventMass (fun ξ : K4Assignments n => ∀ e, witnessEdgeEvent A B e (ξ e)) =
      ∏ e : K4Edge, ((edgeTargetSlice A B e).card.choose (edgeSourceSlice A e).card : ℝ) /
        n.choose (edgeSourceSlice A e).card := by
  rw [finiteEventMass_pi_events]
  simp_rw [witnessEdgeEvent_mass]

def SmallNeighborhoodPair (h : ℝ) (A B : Finset (LiftFiber n)) : Prop :=
  A.Nonempty ∧ 2*A.card ≤ Fintype.card (LiftFiber n) ∧
    A ⊆ B ∧ (B.card : ℝ) < (1+h)*A.card

instance (h : ℝ) (A B : Finset (LiftFiber n)) : Decidable (SmallNeighborhoodPair h A B) :=
  Classical.propDecidable _

def badNeighborhoodPairEvent (h : ℝ) (z : Finset (LiftFiber n) × Finset (LiftFiber n))
    (ξ : K4Assignments n) : Prop :=
  SmallNeighborhoodPair h z.1 z.2 ∧ ∀ e, witnessEdgeEvent z.1 z.2 e (ξ e)

theorem badExpanded_implies_small_neighborhood (h : ℝ) (ξ : K4Assignments n)
    (hb : ¬ stdK4Expanded ξ h) :
    ∃ z, badNeighborhoodPairEvent h z ξ := by
  classical
  unfold stdK4Expanded at hb
  push_neg at hb
  obtain ⟨A,hn,hhalf,hb⟩ := hb
  let B := closedNbrs (stdK4Adj ξ) A
  have hsub : A ⊆ B := fun a ha => (mem_closedNbrs _ _ _).mpr (Or.inl ha)
  have hbc := outsideNbrs_card_le_boundary ξ A
  have hsum := closedNbrs_card_eq (stdK4Adj ξ) A
  have hbc' : ((outsideNbrs (stdK4Adj ξ) A).card : ℝ) ≤ boundaryCount (stdK4Adj ξ) A := by
    exact_mod_cast hbc
  have hsum' : ((outsideNbrs (stdK4Adj ξ) A).card : ℝ)+A.card = (B.card : ℝ) := by
    exact_mod_cast hsum
  refine ⟨(A,B),⟨hn,hhalf,hsub,?_⟩,fun e => witnessEdgeEvent_of_closedNbrs ξ A e⟩
  nlinarith

theorem badNeighborhoodPairEvent_mass (h : ℝ) (z : Finset (LiftFiber n) × Finset (LiftFiber n)) :
    finiteEventMass (badNeighborhoodPairEvent h z) =
      if SmallNeighborhoodPair h z.1 z.2 then
        ∏ e : K4Edge, ((edgeTargetSlice z.1 z.2 e).card.choose (edgeSourceSlice z.1 e).card : ℝ) /
          n.choose (edgeSourceSlice z.1 e).card
      else 0 := by
  classical
  by_cases hz : SmallNeighborhoodPair h z.1 z.2
  · rw [if_pos hz]
    exact (finiteEventMass_congr _ _ (fun ξ => and_iff_right hz)).trans
      (witnessAllEdgeEvent_mass z.1 z.2)
  · rw [if_neg hz]
    exact (finiteEventMass_congr _ _ (fun ξ => by unfold badNeighborhoodPairEvent; simp [hz])).trans
      finiteEventMass_false

theorem stdK4_badExpansion_union_bound (h : ℝ) (n : ℕ) :
    finiteEventMass (fun ξ : K4Assignments n => ¬ stdK4Expanded ξ h) ≤
      ∑ z : Finset (LiftFiber n) × Finset (LiftFiber n),
        if SmallNeighborhoodPair h z.1 z.2 then
          ∏ e : K4Edge, ((edgeTargetSlice z.1 z.2 e).card.choose (edgeSourceSlice z.1 e).card : ℝ) /
            n.choose (edgeSourceSlice z.1 e).card
        else 0 := by
  classical
  calc
    _ ≤ finiteEventMass (fun ξ : K4Assignments n => ∃ z, badNeighborhoodPairEvent h z ξ) :=
      finiteEventMass_mono _ _ (fun ξ hb => badExpanded_implies_small_neighborhood h ξ hb)
    _ ≤ ∑ z, finiteEventMass (badNeighborhoodPairEvent h z) :=
      finiteEventMass_union_le (badNeighborhoodPairEvent h)
    _ = _ := by simp_rw [badNeighborhoodPairEvent_mass]

end
end FarmerJohnson.CK
#print axioms FarmerJohnson.CK.finiteEventMass_pi_events
#print axioms FarmerJohnson.CK.finiteEventMass_false
#print axioms FarmerJohnson.CK.stdK4Adj_symm
#print axioms FarmerJohnson.CK.outsideNbrs_card_le_boundary
#print axioms FarmerJohnson.CK.mem_liftSlice
#print axioms FarmerJohnson.CK.liftSlice_map_subset_closedNbrs
#print axioms FarmerJohnson.CK.witnessEdgeEvent_of_closedNbrs
#print axioms FarmerJohnson.CK.witnessEdgeEvent_mass
#print axioms FarmerJohnson.CK.witnessAllEdgeEvent_mass
#print axioms FarmerJohnson.CK.badExpanded_implies_small_neighborhood
#print axioms FarmerJohnson.CK.badNeighborhoodPairEvent_mass
#print axioms FarmerJohnson.CK.stdK4_badExpansion_union_bound
