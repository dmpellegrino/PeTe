import FarmerJohnson.CKRemainingLaws
import FarmerJohnson.CKWeightedEdgeGeodesic
import FarmerJohnson.CKLocalTreeReduction
namespace FarmerJohnson.CK
noncomputable section
variable {S : Type*} [Fintype S] [MetricSpace S] {n : ℕ}
variable (P : PermutationLift S n) (δ ε : ℝ)
variable (he : 0<ε) (hw : ∀ u v : LiftVertex S n, ε ≤ liftWeight δ u v)
variable (hc : (liftGraph n P).Preconnected)

theorem liftEdge_weight_cover (u v : LiftVertex S n) (hadj : (liftGraph n P).Adj u v) :
    ∃ e : LiftEdge P, liftEdgeLength P δ e = liftWeight δ u v ∧
      ((liftEdgeStart P e = u ∧ liftEdgeEnd P e = v) ∨
       (liftEdgeStart P e = v ∧ liftEdgeEnd P e = u)) := by
  obtain ⟨e,hh⟩ := exists_liftEdge_of_adj P hadj
  refine ⟨e,?_,hh⟩
  rcases hh with ⟨h1,h2⟩ | ⟨h1,h2⟩
  · rw [liftEdgeLength,h1,h2]
  · rw [liftEdgeLength,h1,h2,liftWeight_symm]

theorem liftRealization_split :
    letI := liftRealizationMetric P δ ε he hw hc
    DistanceSplitting (LiftRealization P δ) := by
  letI := liftVertexMetric P δ ε he hw hc
  intro x y t ht htL
  exact EdgePoint.exists_weighted_geodesic_split (liftEdgeStart P) (liftEdgeEnd P)
    (liftEdge_dist_le P δ ε he hw hc) (G:=liftGraph n P) (liftWeight δ) ε he
    (fun u v _ => hw u v) (liftEdge_weight_cover P δ) hc (fun _ _ => rfl) x y t ht htL

theorem liftRealization_localTree_of_fourPoint (a : ℝ) (ha : 0≤a)
    (hfour : letI := liftRealizationMetric P δ ε he hw hc
      ∀ b : LiftRealization P δ, BallFourPoint b (2*a)) :
    letI := liftRealizationMetric P δ ε he hw hc
    ∀ b : LiftRealization P δ, MetricTreeAxioms (Metric.closedBall b a) := by
  letI := liftRealizationMetric P δ ε he hw hc
  intro b
  exact metricTree_ball_of_split_fourPoint (liftRealization_split P δ ε he hw hc) b a ha (hfour b)

end
end FarmerJohnson.CK
#print axioms FarmerJohnson.CK.liftEdge_weight_cover
#print axioms FarmerJohnson.CK.liftRealization_split
#print axioms FarmerJohnson.CK.liftRealization_localTree_of_fourPoint
