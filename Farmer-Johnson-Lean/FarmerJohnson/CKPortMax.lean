import FarmerJohnson.CKEdgeMetric
namespace FarmerJohnson.CK.EdgePoint
noncomputable section
variable {V E : Type*} {len : E → ℝ} [MetricSpace V] (a b : E → V)
variable (he : ∀ e, dist (a e) (b e) ≤ len e)
include he
omit he in
theorem port_access_bound (x : EdgePoint V E len) (i : Bool) :
    metricDist a b x (.vertex (port a b x i)) ≤ access x i := by
  simpa [Route.cost,port,access] using metricDist_le_cost a b
    (.via i false : Route x (.vertex (port a b x i)))

theorem interior_max_lower (e : E) (t : ℝ) (ht : 0<t) (hl : t<len e)
    (x : EdgePoint V E len) :
    max (metricDist a b (.vertex (a e)) x - t)
      (metricDist a b (.vertex (b e)) x - (len e-t)) ≤
    metricDist a b (.interior e t ht hl) x := by
  let p : EdgePoint V E len := .interior e t ht hl
  have h (i : Bool) := metricDist_triangle a b he (.vertex (port a b p i)) p x
  have aux (i : Bool) : metricDist a b (.vertex (port a b p i)) x - access p i ≤ metricDist a b p x := by
    have H := h i
    rw [metricDist_comm a b (.vertex (port a b p i)) p] at H
    linarith [port_access_bound a b p i]
  exact max_le (aux false) (aux true)

theorem interior_max_same (e : E) (t s : ℝ) (ht : 0<t) (hl : t<len e)
    (hs : 0<s) (hsl : s<len e) (hd : dist (a e) (b e) = len e) :
    let x : EdgePoint V E len := .interior e s hs hsl
    metricDist a b (.interior e t ht hl) x =
    max (metricDist a b (.vertex (a e)) x - t)
      (metricDist a b (.vertex (b e)) x - (len e-t)) := by
  intro x
  refine le_antisymm ?_ (interior_max_lower a b he e t ht hl x)
  have ha : metricDist a b (.vertex (a e)) x ≤ s := by
    rw [metricDist_comm]; exact port_access_bound a b x false
  have hb : metricDist a b x (.vertex (b e)) ≤ len e-s := port_access_bound a b x true
  have H := metricDist_triangle a b he (.vertex (a e)) x (.vertex (b e))
  rw [metricDist_vertex,hd] at H
  rw [metricDist_comm a b (.vertex (b e)) x]
  apply le_trans (metricDist_le_cost a b (.direct e t s ht hl hs hsl))
  change |t-s| ≤ _
  rw [abs_eq_max_neg]
  exact max_le (le_max_of_le_right (by linarith)) (le_max_of_le_left (by linarith))
end
end FarmerJohnson.CK.EdgePoint
#print axioms FarmerJohnson.CK.EdgePoint.port_access_bound
#print axioms FarmerJohnson.CK.EdgePoint.interior_max_lower
#print axioms FarmerJohnson.CK.EdgePoint.interior_max_same
