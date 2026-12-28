import FarmerJohnson.CKLiftSwitch
import FarmerJohnson.CKSwitchNoNewCycle

/-! The switch changes exactly the two matching edges on one base edge. -/
namespace FarmerJohnson.CK
noncomputable section
variable {S : Type*} [Fintype S] {n : ℕ}

def switchRetainedGraph (ξ : LiftAssignments S n) (e : OrientedBaseEdge S)
    (i j : Fin n) : SimpleGraph (LiftVertex S n) :=
  (liftGraph n (assignmentLift ξ)).deleteEdges
    {s(liftAtBase e.val.1 i,liftAtBase e.val.2 (ξ e i)),
     s(liftAtBase e.val.1 j,liftAtBase e.val.2 (ξ e j))}

def liftBaseOf (x : LiftVertex S n) : LiftBase S := (x.1,x.2.1)

omit [Fintype S] in
theorem liftAtBase_projection (a : LiftBase S) (i : Fin n) :
    liftBaseOf (liftAtBase a i) = a := by cases a; rfl

omit [Fintype S] in
theorem liftAtBase_index {a b : LiftBase S} {i j : Fin n}
    (h : liftAtBase a i = liftAtBase b j) : i=j := congrArg (fun v => v.2.2) h

omit [Fintype S] in
theorem liftAtBase_distinct {a b : LiftBase S} {i j : Fin n}
    (h : a ≠ b) : liftAtBase a i ≠ liftAtBase b j :=
  fun hh => h (by simpa only [liftAtBase_projection] using congrArg liftBaseOf hh)

theorem switch_oriented_edge_subset (ξ : LiftAssignments S n) (e : OrientedBaseEdge S)
    (i j : Fin n) (hij : i ≠ j) (k l : Fin n)
    (h : liftAdj n (assignmentLift (switchAssignment ξ e i j))
      (liftAtBase e.val.1 k) (liftAtBase e.val.2 l)) :
    s(liftAtBase e.val.1 k,liftAtBase e.val.2 l) ∈ (switchRetainedGraph ξ e i j).edgeSet ∨
      s(liftAtBase e.val.1 k,liftAtBase e.val.2 l) =
        s(liftAtBase e.val.1 i,liftAtBase e.val.2 (ξ e j)) ∨
      s(liftAtBase e.val.1 k,liftAtBase e.val.2 l) =
        s(liftAtBase e.val.1 j,liftAtBase e.val.2 (ξ e i)) := by
  have hbase : e.val.1 ≠ e.val.2 := fun hh => baseAdj_irrefl _ (hh ▸ e.property.1)
  rcases (liftAdj_switch_oriented ξ e i j k l hij).mp h with ⟨hki,hkj,hkl⟩|⟨rfl,hl⟩|⟨rfl,hl⟩
  · left
    rw [switchRetainedGraph,SimpleGraph.edgeSet_deleteEdges,Set.mem_diff]
    refine ⟨(liftAdj_oriented ξ e k l).mpr hkl,?_⟩
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff,not_or]
    constructor
    · intro hh
      rcases Sym2.eq_iff.mp hh with h|h
      · exact hki (liftAtBase_index h.1)
      · exact liftAtBase_distinct hbase h.1
    · intro hh
      rcases Sym2.eq_iff.mp hh with h|h
      · exact hkj (liftAtBase_index h.1)
      · exact liftAtBase_distinct hbase h.1
  · right; left; rw [←hl]
  · right; right; rw [←hl]

theorem liftSwitch_edge_subset (ξ : LiftAssignments S n) (e : OrientedBaseEdge S)
    (i j : Fin n) (hij : i ≠ j) (d : Sym2 (LiftVertex S n))
    (hd : d ∈ (liftGraph n (assignmentLift (switchAssignment ξ e i j))).edgeSet) :
    d ∈ (switchRetainedGraph ξ e i j).edgeSet ∨
      d = s(liftAtBase e.val.1 i,liftAtBase e.val.2 (ξ e j)) ∨
      d = s(liftAtBase e.val.1 j,liftAtBase e.val.2 (ξ e i)) := by
  induction d using Sym2.ind with
  | h x y =>
    change liftAdj n (assignmentLift (switchAssignment ξ e i j)) x y at hd
    have hx : x = liftAtBase (liftBaseOf x) x.2.2 := by rcases x with ⟨_,_,_⟩; rfl
    have hy : y = liftAtBase (liftBaseOf y) y.2.2 := by rcases y with ⟨_,_,_⟩; rfl
    by_cases hxy : (liftBaseOf x,liftBaseOf y) = e.val
    · have hx' : x = liftAtBase e.val.1 x.2.2 := by rw [←congrArg Prod.fst hxy]; exact hx
      have hy' : y = liftAtBase e.val.2 y.2.2 := by rw [←congrArg Prod.snd hxy]; exact hy
      rw [hx',hy'] at hd ⊢
      exact switch_oriented_edge_subset ξ e i j hij _ _ hd
    by_cases hyx : (liftBaseOf y,liftBaseOf x) = e.val
    · have hx' : x = liftAtBase e.val.2 x.2.2 := by rw [←congrArg Prod.snd hyx]; exact hx
      have hy' : y = liftAtBase e.val.1 y.2.2 := by rw [←congrArg Prod.fst hyx]; exact hy
      rw [Sym2.eq_swap]
      have hd' := liftAdj_symm n (assignmentLift (switchAssignment ξ e i j)) hd
      rw [hx',hy'] at hd' ⊢
      exact switch_oriented_edge_subset ξ e i j hij _ _ hd'
    · left
      rw [switchRetainedGraph,SimpleGraph.edgeSet_deleteEdges,Set.mem_diff]
      have hperm := switch_perm_off ξ e i j (liftBaseOf x) (liftBaseOf y) hxy hyx
      have hold : liftAdj n (assignmentLift ξ) x y := by
        refine ⟨hd.1,?_⟩
        change (assignmentLift ξ).perm (liftBaseOf x) (liftBaseOf y) x.2.2 = y.2.2
        rw [←hperm]
        exact hd.2
      refine ⟨hold,?_⟩
      simp only [Set.mem_insert_iff,Set.mem_singleton_iff,not_or]
      constructor <;> intro hh <;> rcases Sym2.eq_iff.mp hh with ⟨h1,h2⟩|⟨h1,h2⟩
      · apply hxy
        exact Prod.ext (by simpa only [liftAtBase_projection] using congrArg liftBaseOf h1)
          (by simpa only [liftAtBase_projection] using congrArg liftBaseOf h2)
      · apply hyx
        exact Prod.ext (by simpa only [liftAtBase_projection] using congrArg liftBaseOf h2)
          (by simpa only [liftAtBase_projection] using congrArg liftBaseOf h1)
      · apply hxy
        exact Prod.ext (by simpa only [liftAtBase_projection] using congrArg liftBaseOf h1)
          (by simpa only [liftAtBase_projection] using congrArg liftBaseOf h2)
      · apply hyx
        exact Prod.ext (by simpa only [liftAtBase_projection] using congrArg liftBaseOf h2)
          (by simpa only [liftAtBase_projection] using congrArg liftBaseOf h1)

theorem liftSwitch_no_new_short_cycles (ξ : LiftAssignments S n) (e : OrientedBaseEdge S)
    (i j : Fin n) (hij : i ≠ j) (m : ℕ)
    (hfar : ∀ x y,
      (x=liftAtBase e.val.1 i ∨ x=liftAtBase e.val.2 (ξ e i)) →
      (y=liftAtBase e.val.1 j ∨ y=liftAtBase e.val.2 (ξ e j)) →
      ∀ p : (switchRetainedGraph ξ e i j).Walk x y, m ≤ p.length)
    (haux : ∀ p : (switchRetainedGraph ξ e i j).Walk
      (liftAtBase e.val.1 j) (liftAtBase e.val.2 (ξ e j)), m ≤ p.length)
    {b : LiftVertex S n}
    (c : (liftGraph n (assignmentLift (switchAssignment ξ e i j))).Walk b b)
    (hc : c.IsCycle) (hlen : c.length ≤ m) :
    ∀ d ∈ c.edges, d ∈ (switchRetainedGraph ξ e i j).edgeSet :=
  switch_preserves_short_cycles m (liftSwitch_edge_subset ξ e i j hij) hfar haux c hc hlen

end
end FarmerJohnson.CK
#print axioms FarmerJohnson.CK.liftAtBase_projection
#print axioms FarmerJohnson.CK.liftAtBase_index
#print axioms FarmerJohnson.CK.liftAtBase_distinct
#print axioms FarmerJohnson.CK.switch_oriented_edge_subset
#print axioms FarmerJohnson.CK.liftSwitch_edge_subset
#print axioms FarmerJohnson.CK.liftSwitch_no_new_short_cycles
