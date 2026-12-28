import FarmerJohnson.CKBoundedDegreeBalls

/-! A bounded number of auxiliary matching edges are close to a
chosen old edge, independently of the size of the lift. -/
namespace FarmerJohnson.CK
noncomputable section
open Classical

theorem card_preimage_finset_le {A B : Type*} [Fintype A] (f : A → B)
    (hf : Function.Injective f) (s : Finset B) [DecidablePred (fun a => f a ∈ s)] :
    (Finset.univ.filter (fun a => f a ∈ s)).card ≤ s.card := by
  classical
  rw [←Finset.card_image_of_injective _ hf]
  apply Finset.card_le_card
  intro b hb
  obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hb
  exact (Finset.mem_filter.mp ha).2

variable {S : Type*} [Fintype S] {n : ℕ}

def auxNearVertices (ξ : LiftAssignments S n) (e : OrientedBaseEdge S)
    (i : Fin n) (m : ℕ) : Finset (LiftVertex S n) := by
  classical
  let G := liftGraph n (assignmentLift ξ)
  exact nearVertices G m (liftAtBase e.val.1 i) ∪
    nearVertices G m (liftAtBase e.val.2 (ξ e i))

def auxNearIndices (ξ : LiftAssignments S n) (e : OrientedBaseEdge S)
    (i : Fin n) (m : ℕ) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter (fun j =>
    liftAtBase e.val.1 j ∈ auxNearVertices ξ e i m ∨
    liftAtBase e.val.2 (ξ e j) ∈ auxNearVertices ξ e i m)

theorem auxNearVertices_card_le (ξ : LiftAssignments S n) (e : OrientedBaseEdge S)
    (i : Fin n) (m : ℕ) : (auxNearVertices ξ e i m).card ≤ 2*Fintype.card (LiftBase S)^m := by
  classical
  unfold auxNearVertices
  dsimp only
  have h := Finset.card_union_le
    (nearVertices (liftGraph n (assignmentLift ξ)) m (liftAtBase e.val.1 i))
    (nearVertices (liftGraph n (assignmentLift ξ)) m (liftAtBase e.val.2 (ξ e i)))
  have h1 := lift_nearVertices_card_le (assignmentLift ξ) m (liftAtBase e.val.1 i)
  have h2 := lift_nearVertices_card_le (assignmentLift ξ) m (liftAtBase e.val.2 (ξ e i))
  omega

theorem auxNearIndices_card_le (ξ : LiftAssignments S n) (e : OrientedBaseEdge S)
    (i : Fin n) (m : ℕ) : (auxNearIndices ξ e i m).card ≤ 4*Fintype.card (LiftBase S)^m := by
  classical
  let A := auxNearVertices ξ e i m
  let f : Fin n → LiftVertex S n := liftAtBase e.val.1
  let g : Fin n → LiftVertex S n := fun j => liftAtBase e.val.2 (ξ e j)
  have hf : Function.Injective f := fun a b h => liftAtBase_index h
  have hg : Function.Injective g := fun a b h => (ξ e).injective (liftAtBase_index h)
  have h1 := card_preimage_finset_le f hf A
  have h2 := card_preimage_finset_le g hg A
  have hA := auxNearVertices_card_le ξ e i m
  have hEq : auxNearIndices ξ e i m =
      (Finset.univ.filter (fun a => f a ∈ A)) ∪ (Finset.univ.filter (fun a => g a ∈ A)) := by
    ext j
    simp [auxNearIndices,A,f,g]
  rw [hEq]
  have hh := Finset.card_union_le
    (Finset.univ.filter (fun a => f a ∈ A)) (Finset.univ.filter (fun a => g a ∈ A))
  change A.card ≤ 2*Fintype.card (LiftBase S)^m at hA
  calc
    _ ≤ _ := hh
    _ ≤ A.card+A.card := Nat.add_le_add h1 h2
    _ ≤ _ := by omega

theorem auxNearIndices_contains_self (ξ : LiftAssignments S n) (e : OrientedBaseEdge S)
    (i : Fin n) (m : ℕ) : i ∈ auxNearIndices ξ e i m := by
  classical
  unfold auxNearIndices auxNearVertices
  simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_union]
  exact Or.inl (Or.inl (mem_nearVertices_of_walk _ m .nil (by simp)))

theorem auxFar_of_not_near (ξ : LiftAssignments S n) (e : OrientedBaseEdge S)
    (i j : Fin n) (m : ℕ) (h : j ∉ auxNearIndices ξ e i m) :
    ∀ x y, (x=liftAtBase e.val.1 i ∨ x=liftAtBase e.val.2 (ξ e i)) →
      (y=liftAtBase e.val.1 j ∨ y=liftAtBase e.val.2 (ξ e j)) →
      ∀ p : (liftGraph n (assignmentLift ξ)).Walk x y, m < p.length := by
  classical
  intro x y hx hy p
  by_contra! hp
  have hh := mem_nearVertices_of_walk _ m p hp
  apply h
  unfold auxNearIndices auxNearVertices
  simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_union]
  rcases hx with rfl|rfl <;> rcases hy with rfl|rfl
  · exact Or.inl (Or.inl hh)
  · exact Or.inr (Or.inl hh)
  · exact Or.inl (Or.inr hh)
  · exact Or.inr (Or.inr hh)

def farAuxIndices (ξ : LiftAssignments S n) (e : OrientedBaseEdge S)
    (i : Fin n) (m : ℕ) : Finset (Fin n) := by
  classical exact Finset.univ \ auxNearIndices ξ e i m

theorem farAuxIndices_card_lower (ξ : LiftAssignments S n) (e : OrientedBaseEdge S)
    (i : Fin n) (m : ℕ) :
    n - 4*Fintype.card (LiftBase S)^m ≤ (farAuxIndices ξ e i m).card := by
  classical
  unfold farAuxIndices
  rw [Finset.card_sdiff (Finset.subset_univ _),Finset.card_univ,Fintype.card_fin]
  exact Nat.sub_le_sub_left (auxNearIndices_card_le ξ e i m) n

theorem farAuxIndices_ne (ξ : LiftAssignments S n) (e : OrientedBaseEdge S)
    (i j : Fin n) (m : ℕ) (hj : j ∈ farAuxIndices ξ e i m) : i ≠ j := by
  classical
  intro h
  subst j
  exact (Finset.mem_sdiff.mp hj).2 (auxNearIndices_contains_self ξ e i m)

end
end FarmerJohnson.CK
#print axioms FarmerJohnson.CK.card_preimage_finset_le
#print axioms FarmerJohnson.CK.auxNearVertices_card_le
#print axioms FarmerJohnson.CK.auxNearIndices_card_le
#print axioms FarmerJohnson.CK.auxNearIndices_contains_self
#print axioms FarmerJohnson.CK.auxFar_of_not_near
#print axioms FarmerJohnson.CK.farAuxIndices_card_lower
#print axioms FarmerJohnson.CK.farAuxIndices_ne
