import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.Compactness.Compact
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith

/-! Ball Helly theorem for compact metric trees. The only tree-specific
axioms are geodesic distance splitting and the four-point inequality.
No ball-intersection or extension principle is assumed. -/
open Set
namespace FarmerJohnson.CK
noncomputable section

variable {G : Type*} [MetricSpace G]

/-- Geodesic splitting and zero-hyperbolic four-point inequality. -/
structure MetricTreeAxioms (G : Type*) [MetricSpace G] : Prop where
  split : ∀ x y : G, ∀ t : ℝ, 0 ≤ t → t ≤ dist x y →
    ∃ z : G, dist x z = t ∧ dist z y = dist x y-t
  fourPoint : ∀ x y z w : G, dist x y + dist z w ≤
    max (dist x z + dist y w) (dist x w + dist y z)

/-- Two balls intersect whenever their radii add up to at least
the distance between their centers. -/
theorem tree_pair_ball (T : MetricTreeAxioms G) (x y : G) (r s : ℝ)
    (hr : 0 ≤ r) (hs : 0 ≤ s) (hxy : dist x y ≤ r+s) :
    ∃ z : G, dist z x ≤ r ∧ dist z y ≤ s := by
  by_cases h : dist x y ≤ r
  · exact ⟨y, by rwa [dist_comm], by simpa⟩
  · obtain ⟨z,hxz,hzy⟩ := T.split x y r hr (le_of_not_ge h)
    exact ⟨z, by rw [dist_comm,hxz], by linarith⟩

/-- The root gate of a ball is its closest point to the root. Every
point in that ball belongs to a metric segment from the root through
the gate. The gate's root distance is the explicit excess radius. -/
theorem tree_ball_gate (T : MetricTreeAxioms G) (b x : G) (r : ℝ)
    (hr : 0 ≤ r) :
    ∃ z : G, dist b z = max (dist b x-r) 0 ∧ dist z x ≤ r ∧
      ∀ w : G, dist w x ≤ r → dist b z + dist z w = dist b w := by
  by_cases hx : dist b x ≤ r
  · refine ⟨b, ?_, hx, ?_⟩
    · rw [dist_self,max_eq_right (by linarith)]
    · intro w _
      simp
  · have h : 0 ≤ dist b x-r := by linarith
    obtain ⟨z,hbz,hzx⟩ := T.split b x (dist b x-r) h (by linarith)
    have hzxr : dist z x = r := by linarith
    refine ⟨z, by rw [hbz,max_eq_left h], hzxr.le, ?_⟩
    intro w hw
    have hbw : dist b z ≤ dist b w := by
      have htri := dist_triangle b w x
      linarith
    have hfour := T.fourPoint z w b x
    rw [dist_comm z b,dist_comm w b] at hfour
    have hM : max (dist b z+dist w x) (dist z x+dist b w) ≤ dist z x+dist b w :=
      max_le (by linarith) le_rfl
    have hupper := hfour.trans hM
    have hlower := dist_triangle b z w
    linarith

/-- A deepest root gate works simultaneously for a finite family of
pairwise compatible balls. -/
theorem tree_ball_helly_finset (T : MetricTreeAxioms G) (b : G)
    {I : Type*} (u : Finset I) (c : I → G) (r : I → ℝ)
    (hr : ∀ i ∈ u, 0 ≤ r i)
    (hpair : ∀ i ∈ u, ∀ j ∈ u, dist (c i) (c j) ≤ r i+r j) :
    ∃ z : G, ∀ i ∈ u, dist z (c i) ≤ r i := by
  classical
  by_cases h : u.Nonempty
  · obtain ⟨i,hi,himax⟩ := u.exists_max_image (fun i => max (dist b (c i)-r i) 0) h
    obtain ⟨z,hbz,hzi,hgate⟩ := tree_ball_gate T b (c i) (r i) (hr i hi)
    refine ⟨z, ?_⟩
    intro j hj
    obtain ⟨w,hwi,hwj⟩ := tree_pair_ball T (c i) (c j) (r i) (r j)
      (hr i hi) (hr j hj) (hpair i hi j hj)
    have hbw := hgate w hwi
    have hjmax := himax j hj
    have hjroot := le_max_left (dist b (c j)-r j) 0
    have hjb : dist b (c j) ≤ r j+dist b z := by linarith
    have hfour := T.fourPoint (c j) z b w
    rw [dist_comm (c j) b,dist_comm (c j) w,dist_comm z b] at hfour
    have hc : max (dist b (c j)+dist z w) (dist w (c j)+dist b z) ≤
      r j+dist b w := by
      apply max_le
      · linarith
      · linarith [dist_nonneg (x := z) (y := w)]
    have H := hfour.trans hc
    rw [dist_comm]
    linarith
  · refine ⟨b, ?_⟩
    intro i hi
    exact (h ⟨i,hi⟩).elim

/-- Arbitrary families of compatible closed balls in compact metric
trees have nonempty intersection. -/
theorem compact_tree_ball_helly [CompactSpace G] (T : MetricTreeAxioms G) (b : G)
    {I : Type*} (c : I → G) (r : I → ℝ)
    (hr : ∀ i, 0 ≤ r i) (hpair : ∀ i j, dist (c i) (c j) ≤ r i+r j) :
    ∃ z : G, ∀ i, dist z (c i) ≤ r i := by
  classical
  let U (i : I) := Metric.closedBall (c i) (r i)
  obtain ⟨z,hz⟩ := (isCompact_univ : IsCompact (Set.univ : Set G)).inter_iInter_nonempty U
    (fun _ => Metric.isClosed_closedBall) (fun u => by
      obtain ⟨x,hx⟩ := tree_ball_helly_finset T b u c r (fun i _ => hr i)
        (fun i _ j _ => hpair i j)
      exact ⟨x, Set.mem_univ _, by simpa [U,Set.mem_iInter,Metric.mem_closedBall] using hx⟩)
  exact ⟨z,fun i => Set.mem_iInter.mp hz.2 i⟩

/-- Local form used by the graph-tube extension: the stronger global
Helly result in fact does not need the center bound. -/
theorem compact_tree_local_ball_helly [CompactSpace G] (T : MetricTreeAxioms G)
    (a : ℝ) (b : G) (P : Set (G×ℝ))
    (h : ∀ p ∈ P, dist p.1 b ≤ a ∧ 0 ≤ p.2)
    (hpair : ∀ p ∈ P, ∀ q ∈ P, dist p.1 q.1 ≤ p.2+q.2) :
    ∃ z : G, ∀ p ∈ P, dist z p.1 ≤ p.2 := by
  obtain ⟨z,hz⟩ := compact_tree_ball_helly T b
    (fun p : P => p.val.1) (fun p : P => p.val.2) (fun p => (h p.val p.property).2)
    (fun p q => hpair p.val p.property q.val q.property)
  exact ⟨z,fun p hp => hz ⟨p,hp⟩⟩

end
end FarmerJohnson.CK
#print axioms FarmerJohnson.CK.tree_pair_ball
#print axioms FarmerJohnson.CK.tree_ball_gate
#print axioms FarmerJohnson.CK.tree_ball_helly_finset
#print axioms FarmerJohnson.CK.compact_tree_ball_helly
#print axioms FarmerJohnson.CK.compact_tree_local_ball_helly
