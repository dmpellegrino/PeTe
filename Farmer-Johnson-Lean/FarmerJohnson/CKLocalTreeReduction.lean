import FarmerJohnson.CKLocalTree

/-! In a geodesic metric space, local four-point inequalities on a
slightly larger ball force the smaller closed ball to be a metric
tree (in particular the smaller ball is geodesically convex). -/
namespace FarmerJohnson.CK
noncomputable section
variable {G : Type*} [MetricSpace G]

def DistanceSplitting (G : Type*) [MetricSpace G] : Prop :=
  ∀ x y : G, ∀ t : ℝ, 0 ≤ t → t ≤ dist x y →
    ∃ z : G, dist x z = t ∧ dist z y = dist x y-t

def BallFourPoint (b : G) (a : ℝ) : Prop :=
  ∀ x y z w : G, dist x b ≤ a → dist y b ≤ a →
    dist z b ≤ a → dist w b ≤ a →
    dist x y + dist z w ≤ max (dist x z+dist y w) (dist x w+dist y z)

theorem ball_split_inside_of_fourPoint (hsplit : DistanceSplitting G)
    (b : G) (a : ℝ) (ha : 0 ≤ a) (hfour : BallFourPoint b (2*a))
    (x y : Metric.closedBall b a) (t : ℝ) (ht : 0 ≤ t) (htxy : t ≤ dist x y) :
    ∃ z : Metric.closedBall b a, dist x z = t ∧ dist z y = dist x y-t := by
  obtain ⟨z,hxz,hzy⟩ := hsplit x.val y.val t ht htxy
  change t ≤ dist x.val y.val at htxy
  have hx : dist x.val b ≤ a := x.property
  have hy : dist y.val b ≤ a := y.property
  have hzx : dist z x.val = t := by rwa [dist_comm]
  have hxy : dist x.val y.val ≤ 2*a := by
    linarith [dist_triangle x.val b y.val,dist_comm b y.val]
  have hz : dist z b ≤ 2*a := by
    by_cases h : t ≤ a
    · linarith [dist_triangle z x.val b]
    · linarith [dist_triangle z y.val b]
  have H := hfour x.val y.val b z (by linarith) (by linarith)
    (by simpa using (show 0 ≤ 2*a by positivity)) hz
  rw [dist_comm b z,dist_comm y.val z,dist_comm y.val b] at H
  have H' : max (dist x.val b+dist z y.val) (dist x.val z+dist b y.val) ≤
      a + dist x.val y.val := by
    apply max_le <;> linarith [dist_comm b y.val]
  have H'' := H.trans H'
  have hza : dist z b ≤ a := by linarith
  exact ⟨⟨z,hza⟩,hxz,hzy⟩

theorem metricTree_ball_of_split_fourPoint (hsplit : DistanceSplitting G)
    (b : G) (a : ℝ) (ha : 0 ≤ a) (hfour : BallFourPoint b (2*a)) :
    MetricTreeAxioms (Metric.closedBall b a) := by
  refine ⟨ball_split_inside_of_fourPoint hsplit b a ha hfour,?_⟩
  intro x y z w
  have hx : dist x.val b ≤ a := x.property
  have hy : dist y.val b ≤ a := y.property
  have hz : dist z.val b ≤ a := z.property
  have hw : dist w.val b ≤ a := w.property
  exact hfour x.val y.val z.val w.val (by linarith) (by linarith) (by linarith) (by linarith)

end
end FarmerJohnson.CK
#print axioms FarmerJohnson.CK.ball_split_inside_of_fourPoint
#print axioms FarmerJohnson.CK.metricTree_ball_of_split_fourPoint
