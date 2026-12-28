import FarmerJohnson.CKBadSlotDecrease
import FarmerJohnson.CKSwitchNoNewCycleStrong
open scoped ENat
namespace FarmerJohnson.CK
noncomputable section
variable {S : Type*} [Fintype S] {n : ℕ}

theorem retain_far (ξ : LiftAssignments S n) (e : OrientedBaseEdge S) (i j : Fin n)
    (hij : i ≠ j) (m : ℕ) (hg : (m:ℕ∞) ≤ (assignedGraph ξ).egirth)
    (hfar : ∀ x y,
      (x=liftAtBase e.val.1 i ∨ x=liftAtBase e.val.2 (ξ e i)) →
      (y=liftAtBase e.val.1 j ∨ y=liftAtBase e.val.2 (ξ e j)) →
      ∀ p : (liftGraph n (assignmentLift ξ)).Walk x y, m ≤ p.length)
    : RetainsCycles ξ e i j m := by
  let R := switchRetainedGraph ξ e i j
  let G := liftGraph n (assignmentLift ξ)
  let u := liftAtBase e.val.1 i
  let v := liftAtBase e.val.2 (ξ e i)
  let s₀ := liftAtBase e.val.1 j
  let t := liftAtBase e.val.2 (ξ e j)
  have hRG : R ≤ G := SimpleGraph.deleteEdges_le _
  have hfar' : ∀ x y, (x=u ∨ x=v) → (y=s₀ ∨ y=t) →
      ∀ p : R.Walk x y, m ≤ p.length := by
    intro x y hx hy p
    have hp := hfar x y hx hy (p.mapLe hRG)
    simpa only [SimpleGraph.Walk.length_map] using hp
  have he : G.Adj s₀ t := (liftAdj_oriented ξ e j (ξ e j)).mpr rfl
  have hnotaux : s(s₀,t) ∉ R.edgeSet := by
    change s(s₀,t) ∉ (G.deleteEdges {s(u,v),s(s₀,t)}).edgeSet
    rw [SimpleGraph.edgeSet_deleteEdges]
    simp
  have haux := aux_detour_of_girth m hg he hRG hnotaux
  intro c
  exact switch_preserves_short_cycles_strong m (liftSwitch_edge_subset ξ e i j hij)
    hfar' haux c.2.val c.2.property.1 c.2.property.2

omit [Fintype S] in
theorem next_girth {G : SimpleGraph (LiftVertex S n)} (m : ℕ)
    (h : (m:ℕ∞) < G.egirth) : ((m+1:ℕ):ℕ∞) ≤ G.egirth := by
  apply SimpleGraph.le_egirth.mpr
  intro v p hp
  have H := h.trans_le (SimpleGraph.le_egirth.mp (le_refl G.egirth) v p hp)
  have hh : m < p.length := by exact_mod_cast H
  exact_mod_cast Nat.succ_le_of_lt hh
end
end FarmerJohnson.CK
#print axioms FarmerJohnson.CK.retain_far
#print axioms FarmerJohnson.CK.next_girth
