import FarmerJohnson.CKLiftSwitchDecrease
import FarmerJohnson.CKLiftExistenceReduction
open scoped ENat
namespace FarmerJohnson.CK
noncomputable section
variable {S : Type*} [Fintype S] {n : ℕ}
abbrev Slot (S : Type*) [Fintype S] (n : ℕ) := OrientedBaseEdge S × Fin n
abbrev assignedGraph (ξ : LiftAssignments S n) := liftGraph n (assignmentLift ξ)
def slotEdge (ξ : LiftAssignments S n) (q : Slot S n) :=
  s(liftAtBase q.1.val.1 q.2,liftAtBase q.1.val.2 (ξ q.1 q.2))
def badSlots (ξ : LiftAssignments S n) (m : ℕ) : Finset (Slot S n) := by
  classical
  exact Finset.univ.filter fun q => ∃ c : ShortCycle (assignedGraph ξ) m, slotEdge ξ q ∈ c.2.val.edges

theorem mem_badSlots (ξ : LiftAssignments S n) (m : ℕ) (q : Slot S n) :
    q ∈ badSlots ξ m ↔ ∃ c : ShortCycle (assignedGraph ξ) m, slotEdge ξ q ∈ c.2.val.edges := by
  classical
  simp [badSlots]

theorem edge_has_slot (ξ : LiftAssignments S n) (d : Sym2 (LiftVertex S n))
    (hd : d ∈ (assignedGraph ξ).edgeSet) : ∃ q, slotEdge ξ q = d := by
  have aux (x y : LiftVertex S n) (h : (assignedGraph ξ).Adj x y)
      (hlt : baseIndex (liftBaseOf x) < baseIndex (liftBaseOf y)) :
      ∃ q, slotEdge ξ q = s(x,y) := by
    let e : OrientedBaseEdge S := ⟨(liftBaseOf x,liftBaseOf y),h.1,hlt⟩
    have H : ξ e x.2.2 = y.2.2 := (liftAdj_oriented ξ e _ _).mp h
    refine ⟨(e,x.2.2),?_⟩
    change s(x,liftAtBase (liftBaseOf y) (ξ e x.2.2)) = _
    rw [H]
    rfl
  induction d using Sym2.ind with
  | h x y =>
    change (assignedGraph ξ).Adj x y at hd
    rcases lt_trichotomy (baseIndex (liftBaseOf x)) (baseIndex (liftBaseOf y)) with h|h|h
    · exact aux x y hd h
    · have hb : baseAdj (liftBaseOf x) (liftBaseOf y) := hd.1
      rw [baseIndex_injective h] at hb
      exact (baseAdj_irrefl _ hb).elim
    · rw [Sym2.eq_swap]
      exact aux y x hd.symm h

theorem highGirth_of_zero_slots (ξ : LiftAssignments S n) (m : ℕ)
    (h : (badSlots ξ m).card = 0) : highGirthEvent S n m ξ := by
  have H : ((m+1:ℕ):ℕ∞) ≤ (assignedGraph ξ).egirth := by
    apply SimpleGraph.le_egirth.mpr
    intro v p hp
    suffices m+1 ≤ p.length by exact_mod_cast this
    by_contra! hn
    have he : p.edges ≠ [] := by
      intro he
      have hl := p.length_edges
      rw [he,List.length_nil] at hl
      have := hp.three_le_length
      omega
    obtain ⟨d,hd⟩ := List.exists_mem_of_ne_nil _ he
    obtain ⟨q,hq⟩ := edge_has_slot ξ d (p.edges_subset_edgeSet hd)
    have hm := (mem_badSlots ξ m q).mpr ⟨⟨v,⟨p,hp,by omega⟩⟩,by rw [hq]; exact hd⟩
    exact (Finset.card_pos.mpr ⟨q,hm⟩).ne' h
  exact lt_of_lt_of_le (by exact_mod_cast Nat.lt_succ_self m) H
end
end FarmerJohnson.CK
#print axioms FarmerJohnson.CK.mem_badSlots
#print axioms FarmerJohnson.CK.edge_has_slot
#print axioms FarmerJohnson.CK.highGirth_of_zero_slots
