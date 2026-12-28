import FarmerJohnson.CKPortNeighborhood
import FarmerJohnson.CKVertexLocalFourPoint
import FarmerJohnson.CKFourPointReduction
open scoped ENat
namespace FarmerJohnson.CK
noncomputable section
variable {S : Type*} [MetricSpace S] [Fintype S] {n : ℕ}
variable (P : PermutationLift S n) (δ ε : ℝ)
variable (he : 0<ε) (hw : ∀ u v : LiftVertex S n, ε ≤ liftWeight δ u v)
variable (hc : (liftGraph n P).Preconnected)

theorem lift_vertex_neighborhood (N : ℕ) (A : ℝ) (hN : 12*A < (N:ℝ)*ε)
    (hg : (N:ℕ∞) ≤ (liftGraph n P).egirth) (b : LiftVertex S n) :
    letI := liftVertexMetric P δ ε he hw hc
    FourPointOn (Metric.closedBall b A) := by
  classical
  letI := liftVertexMetric P δ ε he hw hc
  intro x hx y hy z hz w hw'
  have H := weightedDist_vertex_ball_fourPoint (G:=liftGraph n P) (liftWeight δ) ε he
    (fun u v _ => hw u v) (liftWeight_symm δ) hc N A hN hg b x z y w hx hz hy hw'
  change dist x y + dist z w ≤ max (dist x z + dist y w) (dist x w + dist z y) at H
  rw [dist_comm z y] at H
  exact H

theorem lift_edge_upper (L : ℝ) (hδ : δ ≤ L) (hs : ∀ x y : S, dist x y ≤ L) :
    ∀ e : LiftEdge P, liftEdgeLength P δ e ≤ L := by
  intro e
  unfold liftEdgeLength liftWeight
  split
  · exact hδ
  · exact hs _ _
end
end FarmerJohnson.CK
#print axioms FarmerJohnson.CK.lift_vertex_neighborhood
#print axioms FarmerJohnson.CK.lift_edge_upper
