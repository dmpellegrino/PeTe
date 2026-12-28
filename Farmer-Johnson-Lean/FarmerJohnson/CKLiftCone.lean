import FarmerJohnson.CKEdgeCone
import FarmerJohnson.CKLiftNeighborhood
namespace FarmerJohnson.CK
noncomputable section
open scoped ENat
variable {S : Type*} [MetricSpace S] [Fintype S] {n : ℕ}
variable (P : PermutationLift S n) (δ ε : ℝ)
variable (he : 0<ε) (hw : ∀ u v : LiftVertex S n, ε ≤ liftWeight δ u v)
variable (hc : (liftGraph n P).Preconnected)
variable (N : ℕ) (hg : (N:ℕ∞) ≤ (liftGraph n P).egirth)
include hg in
theorem lift_cone (A : ℝ) (hN : 4*A+ε < (N:ℝ)*ε)
    (o : LiftVertex S n) (e : LiftEdge P) (z : LiftVertex S n) :
    letI := liftVertexMetric P δ ε he hw hc
    dist (liftEdgeStart P e) o ≤ A → dist (liftEdgeEnd P e) o ≤ A → dist z o ≤ A →
    dist (liftEdgeStart P e) z = liftEdgeLength P δ e + dist (liftEdgeEnd P e) z ∨
    dist (liftEdgeEnd P e) z = liftEdgeLength P δ e + dist (liftEdgeStart P e) z := by
  classical
  letI := liftVertexMetric P δ ε he hw hc
  intro hu hv hz
  have H : dist z (liftEdgeStart P e) + dist z (liftEdgeEnd P e) + ε < (N:ℝ)*ε := by
    linarith [dist_triangle z o (liftEdgeStart P e),dist_triangle z o (liftEdgeEnd P e),
      dist_comm o (liftEdgeStart P e),dist_comm o (liftEdgeEnd P e)]
  rw [dist_comm (liftEdgeStart P e) z,dist_comm (liftEdgeEnd P e) z]
  exact weightedDist_edge_cone (liftWeight δ) (liftWeight_symm δ) ε he
    (fun u v _ => hw u v) hc N hg (liftEdge_adj P e) H

include hg in
theorem lift_edge_exact (e : LiftEdge P) (hN : liftEdgeLength P δ e + ε < (N:ℝ)*ε) :
    letI := liftVertexMetric P δ ε he hw hc
    dist (liftEdgeStart P e) (liftEdgeEnd P e) = liftEdgeLength P δ e := by
  classical
  exact weightedDist_adj_eq (liftWeight δ) (liftWeight_symm δ) ε he
    (fun u v _ => hw u v) hc N hg (liftEdge_adj P e) hN

omit [MetricSpace S] in
theorem lift_edge_unique (e f : LiftEdge P)
    (h : (liftEdgeStart P e = liftEdgeStart P f ∧ liftEdgeEnd P e = liftEdgeEnd P f) ∨
      (liftEdgeStart P e = liftEdgeEnd P f ∧ liftEdgeEnd P e = liftEdgeStart P f)) : e=f := by
  rcases h with ⟨h1,h2⟩ | ⟨h1,h2⟩
  · exact Subtype.ext (Prod.ext h1 h2)
  · have H : liftVertexIndex (liftEdgeStart P e) < liftVertexIndex (liftEdgeEnd P e) := e.property.2
    rw [h1,h2] at H
    exact (lt_asymm H f.property.2).elim
end
end FarmerJohnson.CK
#print axioms FarmerJohnson.CK.lift_cone
#print axioms FarmerJohnson.CK.lift_edge_exact
#print axioms FarmerJohnson.CK.lift_edge_unique
