import FarmerJohnson.CKPermutationLift
open scoped BigOperators
namespace FarmerJohnson.CK
noncomputable section
variable {S : Type*} [Fintype S]

def baseIndex : LiftBase S → Fin (Fintype.card (LiftBase S)) :=
  Fintype.equivFin (LiftBase S)

theorem baseIndex_injective : Function.Injective (baseIndex (S:=S)) :=
  (Fintype.equivFin (LiftBase S)).injective

def OrientedBaseEdge (S : Type*) [Fintype S] :=
  {a : LiftBase S × LiftBase S // baseAdj a.1 a.2 ∧ baseIndex a.1 < baseIndex a.2}

instance : Fintype (OrientedBaseEdge S) := by
  unfold OrientedBaseEdge
  classical
  infer_instance

abbrev LiftAssignments (S : Type*) [Fintype S] (n : ℕ) :=
  OrientedBaseEdge S → Equiv.Perm (Fin n)

def orientedPerm {n : ℕ} (ξ : LiftAssignments S n) (a b : LiftBase S) :
    Equiv.Perm (Fin n) := by
  classical
  exact if h : baseAdj a b ∧ baseIndex a < baseIndex b then ξ ⟨(a,b),h⟩
    else if h' : baseAdj b a ∧ baseIndex b < baseIndex a then (ξ ⟨(b,a),h'⟩).symm
    else Equiv.refl _
theorem orientedPerm_inverse {n : ℕ} (ξ : LiftAssignments S n) (a b : LiftBase S)
    (hab : baseAdj a b) : orientedPerm ξ b a = (orientedPerm ξ a b).symm := by
  classical
  have hne : baseIndex a ≠ baseIndex b := by
    intro hh
    have he := baseIndex_injective hh
    subst b
    exact baseAdj_irrefl a hab
  rcases lt_or_gt_of_ne hne with hlt|hgt
  · have h : baseAdj a b ∧ baseIndex a < baseIndex b := ⟨hab,hlt⟩
    have h' : ¬ (baseAdj b a ∧ baseIndex b < baseIndex a) := fun h0 => (not_lt_of_ge hlt.le) h0.2
    simp [orientedPerm,h,h']
  · have h : baseAdj b a ∧ baseIndex b < baseIndex a := ⟨baseAdj_symm hab,hgt⟩
    have h' : ¬ (baseAdj a b ∧ baseIndex a < baseIndex b) := fun h0 => (not_lt_of_ge hgt.le) h0.2
    simp [orientedPerm,h,h']

def assignmentLift {n : ℕ} (ξ : LiftAssignments S n) : PermutationLift S n where
  perm := orientedPerm ξ
  inverse := orientedPerm_inverse ξ

theorem assignmentLift_on_oriented {n : ℕ} (ξ : LiftAssignments S n) (a : OrientedBaseEdge S) :
    (assignmentLift ξ).perm a.val.1 a.val.2 = ξ a := by
  classical
  change orientedPerm ξ a.val.1 a.val.2 = ξ a
  unfold orientedPerm
  rw [dif_pos a.property]
  congr 1

theorem assignmentLift_injective (n : ℕ) : Function.Injective (assignmentLift (S:=S) (n:=n)) := by
  intro ξ η he
  funext a
  rw [← assignmentLift_on_oriented ξ a,← assignmentLift_on_oriented η a,he]

end
end FarmerJohnson.CK
#print axioms FarmerJohnson.CK.baseIndex_injective
#print axioms FarmerJohnson.CK.orientedPerm_inverse
#print axioms FarmerJohnson.CK.assignmentLift_on_oriented
#print axioms FarmerJohnson.CK.assignmentLift_injective
