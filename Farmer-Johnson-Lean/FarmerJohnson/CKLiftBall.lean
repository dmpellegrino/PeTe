import FarmerJohnson.CKLiftCone
import FarmerJohnson.CKPortFourPoint
import FarmerJohnson.CKEdgeSideConsistency
namespace FarmerJohnson.CK
noncomputable section
open scoped ENat
open EdgePoint
variable {S : Type*} [MetricSpace S] [Fintype S] {n : ℕ}
variable (P : PermutationLift S n) (δ ε : ℝ)
variable (he : 0<ε) (hw : ∀ u v : LiftVertex S n, ε ≤ liftWeight δ u v)
variable (hc : (liftGraph n P).Preconnected)
set_option maxHeartbeats 1500000 in
theorem lift_ball_four (N : ℕ) (hg : (N:ℕ∞) ≤ (liftGraph n P).egirth)
    (R L : ℝ) (hR : 0≤R) (hL : 0≤L) (hb : ∀ e, liftEdgeLength P δ e ≤ L)
    (hN : 12*(R+2*L)+ε < (N:ℝ)*ε) :
    letI := liftRealizationMetric P δ ε he hw hc
    ∀ o : LiftRealization P δ, BallFourPoint o R := by
  classical
  letI := liftVertexMetric P δ ε he hw hc
  letI := liftRealizationMetric P δ ε he hw hc
  intro o
  let a := liftEdgeStart P
  let b := liftEdgeEnd P
  let A := R + 2*L
  let c := port a b o false
  let U := Metric.closedBall c A
  have hv : FourPointOn U := lift_vertex_neighborhood P δ ε he hw hc N A (by unfold A; linarith) hg c
  have hlen (e : LiftEdge P) : dist (a e) (b e) = liftEdgeLength P δ e :=
    lift_edge_exact P δ ε he hw hc N hg e (by linarith [hb e])
  have hcone (e : LiftEdge P) (hu : a e ∈ U) (hv' : b e ∈ U) (z : LiftVertex S n) (hz : z ∈ U) :
      EndpointCone (a e) (b e) z := by
    unfold EndpointCone
    rw [dist_comm z (a e),dist_comm z (b e),hlen]
    exact lift_cone P δ ε he hw hc N hg A (by unfold A; linarith) c e z hu hv' hz
  have hdist := liftEdge_dist_le P δ ε he hw hc
  have hsub (x : LiftRealization P δ) (hx : dist x o ≤ R) :
      x ∈ portRegion (len:=liftEdgeLength P δ) a b U :=
    fun i => port_near_ball a b hdist L R hL hb o x hx i
  suffices H : FourPointOn (portRegion (len:=liftEdgeLength P δ) a b U) by
    intro x y z w hx hy hz hw'
    exact H x (hsub x hx) y (hsub y hy) z (hsub z hz) w (hsub w hw')
  apply fourPoint_portRegion a b U hdist (vertex_fourPoint_image a b hdist U hv) (fun e _ _ => hlen e)
  intro e hu hv' x hx hne
  cases x with
  | vertex z =>
    have H := hcone e hu hv' z (hx false)
    unfold EndpointCone at H
    rw [dist_comm z (a e),dist_comm z (b e),hlen] at H
    rcases H with H|H
    · exact Or.inr (fun _ => H)
    · exact Or.inl (fun _ => H)
  | interior f r hr hrl =>
    have hne' : e ≠ f := by
      rintro rfl
      exact hne r hr hrl rfl
    have hf : a f ∈ U := hx false
    have hf' : b f ∈ U := hx true
    have huv : a e ≠ b e := (liftEdge_adj P e).ne
    have H := edge_same_side huv
      (x:=a f) (y:=b f)
      ⟨fun h => hne' (lift_edge_unique P e f (.inl h)),fun h => hne' (lift_edge_unique P e f (.inr h))⟩
      (hv _ hu _ hf' _ hv' _ hf) (hv _ hu _ hf _ hv' _ hf')
      (hcone e hu hv' _ hf) (hcone e hu hv' _ hf')
      (hcone f hf hf' _ hu) (hcone f hf hf' _ hv')
    rw [hlen] at H
    rcases H with H|H
    · left; intro j; cases j; exact H.1; exact H.2
    · right; intro j; cases j; exact H.1; exact H.2
end
end FarmerJohnson.CK
#print axioms FarmerJohnson.CK.lift_ball_four
