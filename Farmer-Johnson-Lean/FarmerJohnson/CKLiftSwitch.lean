import FarmerJohnson.CKLiftAssignments

/-! Swap two inputs of a single oriented base-edge permutation. -/
namespace FarmerJohnson.CK
noncomputable section
variable {S : Type*} [Fintype S] {n : ℕ}

def switchAssignment (ξ : LiftAssignments S n) (e : OrientedBaseEdge S)
    (i j : Fin n) : LiftAssignments S n := by
  classical
  exact Function.update ξ e ((Equiv.swap i j).trans (ξ e))

theorem switchAssignment_at (ξ : LiftAssignments S n) (e : OrientedBaseEdge S)
    (i j : Fin n) : switchAssignment ξ e i j e = (Equiv.swap i j).trans (ξ e) := by
  classical
  simp [switchAssignment]

theorem switchAssignment_off (ξ : LiftAssignments S n) (e f : OrientedBaseEdge S)
    (i j : Fin n) (h : f ≠ e) : switchAssignment ξ e i j f = ξ f := by
  classical
  simp [switchAssignment,h]

theorem switchAssignment_involution (ξ : LiftAssignments S n) (e : OrientedBaseEdge S)
    (i j : Fin n) : switchAssignment (switchAssignment ξ e i j) e i j = ξ := by
  classical
  funext f
  by_cases h : f = e
  · subst f
    rw [switchAssignment_at,switchAssignment_at]
    ext k
    simp
  · rw [switchAssignment_off _ _ _ _ _ h,switchAssignment_off _ _ _ _ _ h]

def liftAtBase (a : LiftBase S) (j : Fin n) : LiftVertex S n := (a.1,a.2,j)

theorem liftAdj_oriented (ξ : LiftAssignments S n) (e : OrientedBaseEdge S)
    (i j : Fin n) :
    liftAdj n (assignmentLift ξ) (liftAtBase e.val.1 i) (liftAtBase e.val.2 j) ↔ ξ e i = j := by
  change baseAdj e.val.1 e.val.2 ∧ (assignmentLift ξ).perm e.val.1 e.val.2 i = j ↔ ξ e i = j
  rw [assignmentLift_on_oriented ξ e]
  exact and_iff_right e.property.1

theorem liftAdj_switch_oriented (ξ : LiftAssignments S n) (e : OrientedBaseEdge S)
    (i j k l : Fin n) (hij : i ≠ j) :
    liftAdj n (assignmentLift (switchAssignment ξ e i j))
      (liftAtBase e.val.1 k) (liftAtBase e.val.2 l) ↔
      (k ≠ i ∧ k ≠ j ∧ ξ e k = l) ∨ (k = i ∧ ξ e j = l) ∨ (k = j ∧ ξ e i = l) := by
  rw [liftAdj_oriented,switchAssignment_at]
  change ξ e (Equiv.swap i j k) = l ↔ _
  by_cases hki : k = i
  · subst k
    simp [hij]
  by_cases hkj : k = j
  · subst k
    simp [hij,Ne.symm hij]
  simp [hki,hkj,Equiv.swap_apply_of_ne_of_ne hki hkj]

theorem switch_perm_off (ξ : LiftAssignments S n) (e : OrientedBaseEdge S)
    (i j : Fin n) (a b : LiftBase S)
    (hab : (a,b) ≠ e.val) (hba : (b,a) ≠ e.val) :
    (assignmentLift (switchAssignment ξ e i j)).perm a b = (assignmentLift ξ).perm a b := by
  classical
  change orientedPerm (switchAssignment ξ e i j) a b = orientedPerm ξ a b
  unfold orientedPerm
  split_ifs with h h'
  · rw [switchAssignment_off]
    exact fun eq => hab (congrArg Subtype.val eq)
  · rw [switchAssignment_off]
    exact fun eq => hba (congrArg Subtype.val eq)
  · rfl

end
end FarmerJohnson.CK
#print axioms FarmerJohnson.CK.switchAssignment_at
#print axioms FarmerJohnson.CK.switchAssignment_off
#print axioms FarmerJohnson.CK.switchAssignment_involution
#print axioms FarmerJohnson.CK.liftAdj_oriented
#print axioms FarmerJohnson.CK.liftAdj_switch_oriented
#print axioms FarmerJohnson.CK.switch_perm_off
