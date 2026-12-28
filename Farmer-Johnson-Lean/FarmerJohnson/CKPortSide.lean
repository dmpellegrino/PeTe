import FarmerJohnson.CKPortMax
namespace FarmerJohnson.CK.EdgePoint
noncomputable section
variable {V E : Type*} {len : E → ℝ} [MetricSpace V] (a b : E → V)
theorem via_side_bound (u v : V) (x p : EdgePoint V E len) (i : Bool)
    (hi : port a b p i = u) (L : ℝ)
    (h : ∀ j, dist v (port a b x j) = L + dist u (port a b x j)) :
    metricDist a b p x ≤ metricDist a b (.vertex v) x - (L-access p i) := by
  obtain ⟨r,hr⟩ := exists_route_eq a b (.vertex v) x
  cases r with
  | via k j =>
    have H := metricDist_le_cost a b (.via i j : Route p x)
    change 0 + dist v (port a b x j) + access x j = _ at hr
    rw [h j] at hr
    simp only [Route.cost,hi] at H
    linarith

theorem interior_max_side (he : ∀ e, dist (a e) (b e) ≤ len e)
    (e : E) (t : ℝ) (ht : 0<t) (hl : t<len e) (x : EdgePoint V E len)
    (h : (∀ j, dist (b e) (port a b x j) = len e + dist (a e) (port a b x j)) ∨
         (∀ j, dist (a e) (port a b x j) = len e + dist (b e) (port a b x j))) :
    metricDist a b (.interior e t ht hl) x =
    max (metricDist a b (.vertex (a e)) x - t)
      (metricDist a b (.vertex (b e)) x - (len e-t)) := by
  refine le_antisymm ?_ (interior_max_lower a b he e t ht hl x)
  rcases h with h|h
  · exact le_max_of_le_right (via_side_bound a b (a e) (b e) x (.interior e t ht hl) false rfl _ h)
  · apply le_max_of_le_left
    have H := via_side_bound a b (b e) (a e) x (.interior e t ht hl) true rfl _ h
    simp only [access] at H
    linarith
end
end FarmerJohnson.CK.EdgePoint
#print axioms FarmerJohnson.CK.EdgePoint.via_side_bound
#print axioms FarmerJohnson.CK.EdgePoint.interior_max_side
