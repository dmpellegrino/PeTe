import FarmerJohnson.CKEdgeGeodesic

/-! The realization of a finite positively weighted graph admits geodesic splits. -/
namespace FarmerJohnson.CK.EdgePoint
noncomputable section
variable {V E : Type*} {len : E → ℝ} [MetricSpace V]
variable (a b : E → V)
variable (he : ∀ e, dist (a e) (b e) ≤ len e)

variable {G : SimpleGraph V} (w : V → V → ℝ) (m : ℝ) (hm : 0 < m)
    (hw : ∀ u v, G.Adj u v → m ≤ w u v)
    (hcover : ∀ u v, G.Adj u v → ∃ e, len e = w u v ∧
      ((a e = u ∧ b e = v) ∨ (a e = v ∧ b e = u)))

include he hm hw hcover

theorem splittable_walk {u v : V} (p : G.Walk u v) :
    Splittable (len:=len) a b (.vertex u) (.vertex v) (walkWeight w p) := by
  induction p with
  | nil => exact splittable_zero a b _
  | @cons u v z h p ih =>
    obtain ⟨e,hlen,hab⟩ := hcover u v h
    have hpos : 0 < len e := by rw [hlen]; exact hm.trans_le (hw u v h)
    have hx : Splittable (len:=len) a b (.vertex u) (.vertex v) (w u v) := by
      have hx := splittable_edge a b he e hpos
      rw [hlen] at hx
      rcases hab with hab|hab
      · simpa [hab.1,hab.2] using hx
      · exact splittable_reverse a b (by simpa [hab.1,hab.2] using hx)
    exact splittable_append a b he (hm.le.trans (hw u v h))
      ((mul_nonneg (Nat.cast_nonneg _) hm.le).trans (walkWeight_lower w m hw p)) hx ih

variable [Fintype V]

theorem splittable_vertex_weighted (hc : G.Preconnected)
    (hd : ∀ u v, dist u v = weightedDist (G:=G) w u v) (u v : V) :
    Splittable (len:=len) a b (.vertex u) (.vertex v) (dist u v) := by
  obtain ⟨p,hp⟩ := exists_weightedDist_walk w m hm hw hc u v
  rw [hd,← hp]
  exact splittable_walk a b he w m hm hw hcover p

theorem exists_weighted_geodesic_split (hc : G.Preconnected)
    (hd : ∀ u v, dist u v = weightedDist (G:=G) w u v)
    (x y : EdgePoint V E len) (t : ℝ) (ht : 0 ≤ t) (htL : t ≤ metricDist a b x y) :
    ∃ z, metricDist a b x z = t ∧ metricDist a b z y = metricDist a b x y - t :=
  exists_geodesic_split a b he (splittable_vertex_weighted a b he w m hm hw hcover hc hd) x y t ht htL

end
end FarmerJohnson.CK.EdgePoint
#print axioms FarmerJohnson.CK.EdgePoint.splittable_walk
#print axioms FarmerJohnson.CK.EdgePoint.splittable_vertex_weighted
#print axioms FarmerJohnson.CK.EdgePoint.exists_weighted_geodesic_split
