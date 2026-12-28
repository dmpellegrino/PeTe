import FarmerJohnson.CKBadSlots
open scoped ENat
namespace FarmerJohnson.CK
noncomputable section
variable {S : Type*} [Fintype S] {n : ℕ}
variable (ξ : LiftAssignments S n) (e : OrientedBaseEdge S) (i j : Fin n) (m : ℕ)

def RetainsCycles : Prop :=
  ∀ c : ShortCycle (assignedGraph (switchAssignment ξ e i j)) m,
    ∀ d ∈ c.2.val.edges, d ∈ (switchRetainedGraph ξ e i j).edgeSet

theorem retained_bad_slot (hij : i ≠ j) (hr : RetainsCycles ξ e i j m)
    (q : Slot S n) (hq : q ∈ badSlots (switchAssignment ξ e i j) m) :
    q ∈ badSlots ξ m ∧ q ≠ (e,i) := by
  classical
  let η := switchAssignment ξ e i j
  obtain ⟨c,hc⟩ := (mem_badSlots η m q).mp hq
  have hRG : switchRetainedGraph ξ e i j ≤ assignedGraph ξ := SimpleGraph.deleteEdges_le _
  have hold := SimpleGraph.edgeSet_mono hRG (hr c _ hc)
  have heq : η q.1 q.2 = ξ q.1 q.2 := by
    exact ((liftAdj_oriented ξ q.1 q.2 (η q.1 q.2)).mp hold).symm
  have hsame : slotEdge ξ q = slotEdge η q := by unfold slotEdge; rw [heq]
  constructor
  · refine (mem_badSlots ξ m q).mpr ⟨transferShortCycle m
      (G:=assignedGraph ξ) (H:=assignedGraph η) (fun c d hd => SimpleGraph.edgeSet_mono hRG (hr c d hd)) c,?_⟩
    simp only [transferShortCycle,SimpleGraph.Walk.edges_transfer,hsame]
    exact hc
  · rintro rfl
    change switchAssignment ξ e i j e i = ξ e i at heq
    rw [switchAssignment_at,Equiv.trans_apply,Equiv.swap_apply_left] at heq
    exact hij ((ξ e).injective heq).symm

theorem badSlots_decrease (hij : i ≠ j) (hr : RetainsCycles ξ e i j m)
    (hi : (e,i) ∈ badSlots ξ m) :
    (badSlots (switchAssignment ξ e i j) m).card < (badSlots ξ m).card := by
  apply Finset.card_lt_card
  exact ⟨fun q hq => (retained_bad_slot ξ e i j m hij hr q hq).1,
    fun h => (retained_bad_slot ξ e i j m hij hr _ (h hi)).2 rfl⟩

theorem retained_girth (hr : RetainsCycles ξ e i j (m+1))
    (hg : highGirthEvent S n m ξ) : highGirthEvent S n m (switchAssignment ξ e i j) := by
  let η := switchAssignment ξ e i j
  have hRG : switchRetainedGraph ξ e i j ≤ assignedGraph ξ := SimpleGraph.deleteEdges_le _
  have H : ((m+1:ℕ):ℕ∞) ≤ (assignedGraph η).egirth := by
    apply SimpleGraph.le_egirth.mpr
    intro v p hp
    suffices m+1 ≤ p.length by exact_mod_cast this
    by_contra! hn
    let c : ShortCycle (assignedGraph η) (m+1) := ⟨v,p,hp,by omega⟩
    have hold : ∀ d ∈ p.edges, d ∈ (assignedGraph ξ).edgeSet :=
      fun d hd => SimpleGraph.edgeSet_mono hRG (hr c d hd)
    have hl : (m:ℕ∞) < ((p.transfer (assignedGraph ξ) hold).length:ℕ∞) :=
      lt_of_lt_of_le hg (SimpleGraph.le_egirth.mp le_rfl v _ (hp.transfer hold))
    rw [SimpleGraph.Walk.length_transfer] at hl
    have : m < p.length := by exact_mod_cast hl
    omega
  exact lt_of_lt_of_le (by exact_mod_cast Nat.lt_succ_self m) H
end
end FarmerJohnson.CK
#print axioms FarmerJohnson.CK.retained_bad_slot
#print axioms FarmerJohnson.CK.badSlots_decrease
#print axioms FarmerJohnson.CK.retained_girth
