import FarmerJohnson.CKLiftSwitchEdges
import FarmerJohnson.CKSwitchAuxDetour
import FarmerJohnson.CKSwitchCycleCount

/-! A switch centered at a bad edge and a distant good edge strictly
decreases the finite number of rooted short cycles. -/
namespace FarmerJohnson.CK
noncomputable section
variable {S : Type*} [Fintype S] {n : ℕ}

theorem liftSwitch_decreases_shortCycle_count (ξ : LiftAssignments S n)
    (e : OrientedBaseEdge S) (i j : Fin n) (hij : i ≠ j) (m : ℕ)
    (cold : ShortCycle (liftGraph n (assignmentLift ξ)) m)
    (hbad : s(liftAtBase e.val.1 i,liftAtBase e.val.2 (ξ e i)) ∈ cold.2.val.edges)
    (hfar : ∀ x y,
      (x=liftAtBase e.val.1 i ∨ x=liftAtBase e.val.2 (ξ e i)) →
      (y=liftAtBase e.val.1 j ∨ y=liftAtBase e.val.2 (ξ e j)) →
      ∀ p : (liftGraph n (assignmentLift ξ)).Walk x y, m ≤ p.length)
    (hgood : ∀ (c : ShortCycle (liftGraph n (assignmentLift ξ)) m),
      s(liftAtBase e.val.1 j,liftAtBase e.val.2 (ξ e j)) ∉ c.2.val.edges) :
    Fintype.card (ShortCycle (liftGraph n (assignmentLift (switchAssignment ξ e i j))) m) <
      Fintype.card (ShortCycle (liftGraph n (assignmentLift ξ)) m) := by
  let R := switchRetainedGraph ξ e i j
  let G := liftGraph n (assignmentLift ξ)
  let H := liftGraph n (assignmentLift (switchAssignment ξ e i j))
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
  have haux : ∀ p : R.Walk s₀ t, m ≤ p.length :=
    no_short_aux_detour m he hRG hnotaux (fun z c hc hcl => hgood ⟨z,⟨c,hc,hcl⟩⟩)
  have hretain (c : ShortCycle H m) : ∀ d ∈ c.2.val.edges, d ∈ R.edgeSet :=
    liftSwitch_no_new_short_cycles ξ e i j hij m hfar' haux c.2.val c.2.property.1 c.2.property.2
  have hold (c : ShortCycle H m) : ∀ d ∈ c.2.val.edges, d ∈ G.edgeSet :=
    fun d hd => SimpleGraph.edgeSet_mono hRG (hretain c d hd)
  have hnotbad : s(u,v) ∉ R.edgeSet := by
    change s(u,v) ∉ (G.deleteEdges {s(u,v),s(s₀,t)}).edgeSet
    rw [SimpleGraph.edgeSet_deleteEdges]
    simp
  exact shortCycle_count_decreases m s(u,v) hold (fun c hc => hnotbad (hretain c _ hc)) cold hbad

end
end FarmerJohnson.CK
#print axioms FarmerJohnson.CK.liftSwitch_decreases_shortCycle_count
