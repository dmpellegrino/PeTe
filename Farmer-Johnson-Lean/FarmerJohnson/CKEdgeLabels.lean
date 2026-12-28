import FarmerJohnson.CKEdgeRoutes
import FarmerJohnson.CKEdgeInterpolation

/-! The labels interpolate affinely over each edge. The label map
contracts every admissible route, before taking the route minimum. -/
namespace FarmerJohnson.CK.EdgePoint
noncomputable section
variable {V E X : Type*} {len : E → ℝ}
variable (a b : E → V)
variable [MetricSpace V] [NormedAddCommGroup X] [NormedSpace ℝ X]

def graphLabel (lab : V → X) : EdgePoint V E len → X
  | .vertex v => lab v
  | .interior e t _ _ => edgeInterpolation (lab (a e)) (lab (b e)) (len e) t

omit [MetricSpace V] in
theorem graphLabel_norm_le (lab : V → X) (B : ℝ) (hl : ∀ v, ‖lab v‖ ≤ B)
    (x : EdgePoint V E len) :
    ‖graphLabel a b lab x‖ ≤ B := by
  cases x with
  | vertex v => exact hl v
  | interior e t ht htl =>
    exact edgeInterpolation_norm_le _ _ (ht.trans htl) ⟨ht.le,htl.le⟩ (hl _) (hl _)

theorem graphLabel_dist_access (lab : V → X)
    (hlip : ∀ v w, dist (lab v) (lab w) ≤ dist v w)
    (he : ∀ e, dist (a e) (b e) ≤ len e)
    (x : EdgePoint V E len) (i : Bool) :
    dist (graphLabel a b lab x) (lab (port a b x i)) ≤ access x i := by
  cases x with
  | vertex v => simp [graphLabel,port,access]
  | interior e t ht htl =>
    have hp : 0 < len e := ht.trans htl
    have hab := (hlip (a e) (b e)).trans (he e)
    cases i
    · simp only [graphLabel,port,access]
      calc
        _ = dist (edgeInterpolation (lab (a e)) (lab (b e)) (len e) t)
          (edgeInterpolation (lab (a e)) (lab (b e)) (len e) 0) := by rw [edgeInterpolation_zero]
        _ ≤ |t-0| := edgeInterpolation_dist_le _ _ hp hab _ _
        _ = t := by simp [abs_of_pos ht]
    · simp only [graphLabel,port,access]
      calc
        _ = dist (edgeInterpolation (lab (a e)) (lab (b e)) (len e) t)
          (edgeInterpolation (lab (a e)) (lab (b e)) (len e) (len e)) := by
            rw [edgeInterpolation_length _ _ hp]
        _ ≤ |t-len e| := edgeInterpolation_dist_le _ _ hp hab _ _
        _ = len e-t := by rw [abs_of_neg (sub_neg.mpr htl)]; ring

theorem graphLabel_dist_le_route (lab : V → X)
    (hlip : ∀ v w, dist (lab v) (lab w) ≤ dist v w)
    (he : ∀ e, dist (a e) (b e) ≤ len e)
    {x y : EdgePoint V E len} (r : Route x y) :
    dist (graphLabel a b lab x) (graphLabel a b lab y) ≤ r.cost a b := by
  cases r with
  | via i j =>
    have hx := graphLabel_dist_access a b lab hlip he x i
    have hy := graphLabel_dist_access a b lab hlip he y j
    rw [dist_comm] at hy
    simp only [Route.cost]
    linarith [dist_triangle (graphLabel a b lab x) (lab (port a b x i)) (graphLabel a b lab y),
      dist_triangle (lab (port a b x i)) (lab (port a b y j)) (graphLabel a b lab y),
      hlip (port a b x i) (port a b y j)]
  | direct e s t hs hsl ht htl =>
    exact edgeInterpolation_dist_le _ _ (hs.trans hsl) ((hlip (a e) (b e)).trans (he e)) _ _

end
end FarmerJohnson.CK.EdgePoint
#print axioms FarmerJohnson.CK.EdgePoint.graphLabel_norm_le
#print axioms FarmerJohnson.CK.EdgePoint.graphLabel_dist_access
#print axioms FarmerJohnson.CK.EdgePoint.graphLabel_dist_le_route
