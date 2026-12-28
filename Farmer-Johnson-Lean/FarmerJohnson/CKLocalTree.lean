import FarmerJohnson.CKTreeHelly

/-! Pass from compact local metric-tree balls in a graph to the
local ball-intersection property used in the tube argument. -/
open Set
namespace FarmerJohnson.CK

variable {G : Type*} [MetricSpace G]

theorem local_ball_helly_of_tree_ball [CompactSpace G] (a : ℝ) (ha : 0 ≤ a)
    (b : G) (T : MetricTreeAxioms (Metric.closedBall b a)) (P : Set (G×ℝ))
    (h : ∀ p ∈ P, dist p.1 b ≤ a ∧ 0 ≤ p.2)
    (hpair : ∀ p ∈ P, ∀ q ∈ P, dist p.1 q.1 ≤ p.2+q.2) :
    ∃ z : G, dist z b ≤ a ∧ ∀ p ∈ P, dist z p.1 ≤ p.2 := by
  letI : CompactSpace (Metric.closedBall b a) :=
    isCompact_iff_compactSpace.mp Metric.isClosed_closedBall.isCompact
  let root : Metric.closedBall b a := ⟨b,by simpa [Metric.mem_closedBall]⟩
  let c (p : P) : Metric.closedBall b a := ⟨p.val.1,(h p.val p.property).1⟩
  obtain ⟨z,hz⟩ := compact_tree_ball_helly T root c (fun p => p.val.2)
    (fun p => (h p.val p.property).2) (fun p q => hpair p.val p.property q.val q.property)
  exact ⟨z.val,z.property,fun p hp => hz ⟨p,hp⟩⟩

/-- Global local-Helly condition, assuming exactly the local compact
tree structure of the graph balls at the prescribed radius. -/
theorem local_ball_helly_of_tree_balls [CompactSpace G] (a : ℝ) (ha : 0 ≤ a)
    (T : ∀ b : G, MetricTreeAxioms (Metric.closedBall b a)) :
    ∀ b (P : Set (G×ℝ)), (∀ p ∈ P, dist p.1 b ≤ a ∧ 0 ≤ p.2) →
      (∀ p ∈ P, ∀ q ∈ P, dist p.1 q.1 ≤ p.2+q.2) →
      ∃ z : G, ∀ p ∈ P, dist z p.1 ≤ p.2 := by
  intro b P h hp
  obtain ⟨z,_,hz⟩ := local_ball_helly_of_tree_ball a ha b (T b) P h hp
  exact ⟨z,hz⟩

end FarmerJohnson.CK
#print axioms FarmerJohnson.CK.local_ball_helly_of_tree_ball
#print axioms FarmerJohnson.CK.local_ball_helly_of_tree_balls
