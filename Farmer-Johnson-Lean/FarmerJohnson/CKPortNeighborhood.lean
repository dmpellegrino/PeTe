import FarmerJohnson.CKEdgeRealization
import FarmerJohnson.CKPortMax
import FarmerJohnson.CKEdgeSplitFourPoint
namespace FarmerJohnson.CK.EdgePoint
noncomputable section
variable {V E : Type*} {len : E → ℝ} [MetricSpace V] (a b : E → V)
variable (he : ∀ e, dist (a e) (b e) ≤ len e)
include he in
theorem port_near_ball (L R : ℝ) (hL : 0 ≤ L) (hb : ∀ e, len e ≤ L)
    (o x : EdgePoint V E len) (hx : metricDist a b x o ≤ R) (i : Bool) :
    dist (port a b x i) (port a b o false) ≤ R+2*L := by
  have h (p : EdgePoint V E len) (j : Bool) : access p j ≤ L := by
    cases p with
    | vertex => exact hL
    | interior e r hr hl =>
      cases j <;> simp only [access] <;> linarith [hb e]
  have H := metricDist_triangle a b he (.vertex (port a b x i)) x (.vertex (port a b o false))
  rw [metricDist_vertex,metricDist_comm a b (.vertex (port a b x i)) x] at H
  linarith [metricDist_triangle a b he x o (.vertex (port a b o false)),
    port_access_bound a b x i,port_access_bound a b o false,h x i,h o false]

theorem vertex_fourPoint_image (s : Set V) (h : FourPointOn s) :
    letI := edgeMetric a b he
    FourPointOn ((vertex : V → EdgePoint V E len) '' s) := by
  letI := edgeMetric a b he
  rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ _ ⟨z,hz,rfl⟩ _ ⟨w,hw,rfl⟩
  have H := edgeVertex_isometry a b he
  simpa only [H.dist_eq] using h x hx y hy z hz w hw
end
end FarmerJohnson.CK.EdgePoint
#print axioms FarmerJohnson.CK.EdgePoint.port_near_ball
#print axioms FarmerJohnson.CK.EdgePoint.vertex_fourPoint_image
