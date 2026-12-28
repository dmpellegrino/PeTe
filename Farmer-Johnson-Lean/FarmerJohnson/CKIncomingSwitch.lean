import FarmerJohnson.CKBadSlots
import FarmerJohnson.CKBoundedDegreeBalls

/-! A far switch centered at a bad slot can be recovered from its label.
The previous bad edge has a short retained detour in the output graph.
This gives a linear-in-n bound on all potential incoming switch labels. -/
open scoped BigOperators
namespace FarmerJohnson.CK
noncomputable section

variable {V : Type*} {G : SimpleGraph V}

theorem cycle_detour_subset {v u w : V} (p : G.Walk v v)
    (hp : p.IsCycle) (he : s(u,w) ∈ p.edges) :
    ∃ q : G.Walk u w, s(u,w) ∉ q.edges ∧ q.length+1=p.length ∧
      ∀ e ∈ q.edges, e ∈ p.edges := by
  obtain ⟨x,y,h,l,r,hxy,hp',hl,hr,hlen⟩ := walk_split_no_repeat p hp.isTrail s(u,w) he
  have havoid : s(u,w) ∉ (r.append l).edges := by
    simp [SimpleGraph.Walk.edges_append,hl,hr]
  have hlen' : (r.append l).length+1=p.length := by
    simp [SimpleGraph.Walk.length_append]; omega
  have hsubset : ∀ e ∈ (r.append l).edges, e ∈ p.edges := by
    intro e hh
    rw [SimpleGraph.Walk.edges_append] at hh
    rw [hp',SimpleGraph.Walk.edges_append,SimpleGraph.Walk.edges_cons]
    rcases List.mem_append.mp hh with he|he
    · exact List.mem_append_right _ (List.mem_cons_of_mem _ he)
    · exact List.mem_append_left _ he
  rcases Sym2.eq_iff.mp hxy with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ⟨(r.append l).reverse,
      by simpa only [SimpleGraph.Walk.edges_reverse,List.mem_reverse] using havoid,
      by simpa only [SimpleGraph.Walk.length_reverse] using hlen',
      by simpa only [SimpleGraph.Walk.edges_reverse,List.mem_reverse] using hsubset⟩
  · exact ⟨r.append l,havoid,hlen',hsubset⟩

variable {S : Type*} [Fintype S] {n : ℕ}

theorem switchAssignment_at_left (ξ : LiftAssignments S n) (e : OrientedBaseEdge S) (i j : Fin n) :
    switchAssignment ξ e i j e i = ξ e j := by
  rw [switchAssignment_at]
  simp

theorem switchAssignment_at_right (ξ : LiftAssignments S n) (e : OrientedBaseEdge S) (i j : Fin n) :
    switchAssignment ξ e i j e j = ξ e i := by
  rw [switchAssignment_at]
  simp

theorem old_edge_retained_in_switch (ξ : LiftAssignments S n) (e : OrientedBaseEdge S)
    (i j : Fin n) (hij : i ≠ j) (a : Sym2 (LiftVertex S n))
    (ha : a ∈ (assignedGraph ξ).edgeSet)
    (hbad : a ≠ slotEdge ξ (e,i)) (haux : a ≠ slotEdge ξ (e,j)) :
    a ∈ (assignedGraph (switchAssignment ξ e i j)).edgeSet := by
  let η := switchAssignment ξ e i j
  have H := liftSwitch_edge_subset η e i j hij a (by
    rw [show switchAssignment η e i j = ξ from switchAssignment_involution ξ e i j]
    exact ha)
  rcases H with h|h|h
  · exact SimpleGraph.edgeSet_mono (SimpleGraph.deleteEdges_le _) h
  · rw [show η e j = ξ e i from switchAssignment_at_right ξ e i j] at h
    exact (hbad h).elim
  · rw [show η e i = ξ e j from switchAssignment_at_left ξ e i j] at h
    exact (haux h).elim

theorem incoming_near_of_bad_far (ξ : LiftAssignments S n) (m : ℕ)
    (q : Slot S n) (j : Fin n) (hij : q.2 ≠ j) (hbad : q ∈ badSlots ξ m)
    (hfar : ∀ x y,
      (x=liftAtBase q.1.val.1 q.2 ∨ x=liftAtBase q.1.val.2 (ξ q.1 q.2)) →
      (y=liftAtBase q.1.val.1 j ∨ y=liftAtBase q.1.val.2 (ξ q.1 j)) →
      ∀ p : (assignedGraph ξ).Walk x y, m ≤ p.length) :
    liftAtBase q.1.val.2 ((switchAssignment ξ q.1 q.2 j) q.1 j) ∈
      nearVertices (assignedGraph (switchAssignment ξ q.1 q.2 j)) m (liftAtBase q.1.val.1 q.2) := by
  classical
  obtain ⟨c,hc⟩ := (mem_badSlots ξ m q).mp hbad
  obtain ⟨p,hp,hpl,_⟩ := cycle_detour_subset c.2.val c.2.property.1 hc
  have hpa : slotEdge ξ (q.1,j) ∉ p.edges := by
    intro he
    have hs : liftAtBase q.1.val.1 j ∈ p.support := p.fst_mem_support_of_mem_edges he
    have ht := hfar (liftAtBase q.1.val.1 q.2) (liftAtBase q.1.val.1 j)
      (Or.inl rfl) (Or.inl rfl) (p.takeUntil _ hs)
    have hlen := p.length_takeUntil_le hs
    have hcL := c.2.property.2
    omega
  have hret : ∀ a ∈ p.edges, a ∈ (assignedGraph (switchAssignment ξ q.1 q.2 j)).edgeSet := by
    intro a hae
    apply old_edge_retained_in_switch ξ q.1 q.2 j hij a (p.edges_subset_edgeSet hae)
    · intro he
      apply hp
      change slotEdge ξ (q.1,q.2) ∈ p.edges
      rwa [←he]
    · intro he
      exact hpa (he ▸ hae)
  rw [switchAssignment_at_right]
  apply mem_nearVertices_of_walk _ m (p.transfer _ hret)
  rw [SimpleGraph.Walk.length_transfer]
  have hcL := c.2.property.2
  omega

def incomingIndices (η : LiftAssignments S n) (m : ℕ) (q : Slot S n) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter fun j => liftAtBase q.1.val.2 (η q.1 j) ∈
    nearVertices (assignedGraph η) m (liftAtBase q.1.val.1 q.2)

theorem mem_incomingIndices (η : LiftAssignments S n) (m : ℕ) (q : Slot S n) (j : Fin n) :
    j ∈ incomingIndices η m q ↔ liftAtBase q.1.val.2 (η q.1 j) ∈
      nearVertices (assignedGraph η) m (liftAtBase q.1.val.1 q.2) := by
  classical
  simp [incomingIndices]

theorem incomingIndices_card_le (η : LiftAssignments S n) (m : ℕ) (q : Slot S n) :
    (incomingIndices η m q).card ≤ (Fintype.card (LiftBase S))^m := by
  classical
  let f := fun j : Fin n => liftAtBase q.1.val.2 (η q.1 j)
  have h : Function.Injective f := fun _ _ he => (η q.1).injective (liftAtBase_index he)
  have hs : (incomingIndices η m q).image f ⊆
      nearVertices (assignedGraph η) m (liftAtBase q.1.val.1 q.2) := by
    intro v hv
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hv
    exact (mem_incomingIndices η m q j).mp hj
  rw [← Finset.card_image_of_injective _ h]
  exact (Finset.card_le_card hs).trans (lift_nearVertices_card_le _ m _)

def incomingLabels (η : LiftAssignments S n) (m : ℕ) : Finset (Slot S n × Fin n) := by
  classical
  exact Finset.univ.biUnion fun q : Slot S n =>
    (incomingIndices η m q).map ⟨fun j => (q,j),fun _ _ he => congrArg Prod.snd he⟩

theorem mem_incomingLabels (η : LiftAssignments S n) (m : ℕ) (l : Slot S n × Fin n) :
    l ∈ incomingLabels η m ↔ l.2 ∈ incomingIndices η m l.1 := by
  classical
  rcases l with ⟨q,j⟩
  simp [incomingLabels,Prod.ext_iff]

theorem incomingLabels_card_le (η : LiftAssignments S n) (m : ℕ) :
    (incomingLabels η m).card ≤ Fintype.card (Slot S n)*(Fintype.card (LiftBase S))^m := by
  classical
  unfold incomingLabels
  calc
    _ ≤ ∑ q : Slot S n,
      ((incomingIndices η m q).map ⟨fun j => (q,j),fun _ _ he => congrArg Prod.snd he⟩).card :=
      Finset.card_biUnion_le
    _ = ∑ q : Slot S n, (incomingIndices η m q).card := by simp
    _ ≤ ∑ _q : Slot S n, (Fintype.card (LiftBase S))^m :=
      Finset.sum_le_sum (fun q _ => incomingIndices_card_le η m q)
    _ = _ := by simp

theorem incoming_label_of_bad_far (ξ : LiftAssignments S n) (m : ℕ)
    (q : Slot S n) (j : Fin n) (hij : q.2 ≠ j) (hbad : q ∈ badSlots ξ m)
    (hfar : ∀ x y,
      (x=liftAtBase q.1.val.1 q.2 ∨ x=liftAtBase q.1.val.2 (ξ q.1 q.2)) →
      (y=liftAtBase q.1.val.1 j ∨ y=liftAtBase q.1.val.2 (ξ q.1 j)) →
      ∀ p : (assignedGraph ξ).Walk x y, m ≤ p.length) :
    (q,j) ∈ incomingLabels (switchAssignment ξ q.1 q.2 j) m :=
  (mem_incomingLabels _ _ _).mpr ((mem_incomingIndices _ _ _ _).mpr
    (incoming_near_of_bad_far ξ m q j hij hbad hfar))

end
end FarmerJohnson.CK
#print axioms FarmerJohnson.CK.cycle_detour_subset
#print axioms FarmerJohnson.CK.switchAssignment_at_left
#print axioms FarmerJohnson.CK.switchAssignment_at_right
#print axioms FarmerJohnson.CK.old_edge_retained_in_switch
#print axioms FarmerJohnson.CK.incoming_near_of_bad_far
#print axioms FarmerJohnson.CK.mem_incomingIndices
#print axioms FarmerJohnson.CK.incomingIndices_card_le
#print axioms FarmerJohnson.CK.mem_incomingLabels
#print axioms FarmerJohnson.CK.incomingLabels_card_le
#print axioms FarmerJohnson.CK.incoming_label_of_bad_far
