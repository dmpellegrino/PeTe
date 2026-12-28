import FarmerJohnson.CKEdgeMetric
import FarmerJohnson.CKEdgeInterpolation
open Set
namespace FarmerJohnson.CK.EdgePoint
noncomputable section
variable {V E : Type*} {len : E → ℝ}
variable (a b : E → V)

def edgeChart (e : E) (t : Icc (0:ℝ) (len e)) : EdgePoint V E len :=
  if h0 : t.val = 0 then .vertex (a e)
  else if hL : t.val = len e then .vertex (b e)
  else .interior e t.val (lt_of_le_of_ne t.property.1 (Ne.symm h0))
    (lt_of_le_of_ne t.property.2 hL)

theorem edgeChart_zero (e : E) (t : Icc (0:ℝ) (len e)) (h : t.val = 0) :
    edgeChart a b e t = .vertex (a e) := by simp [edgeChart,h]

theorem edgeChart_length (e : E) (t : Icc (0:ℝ) (len e)) (hl : 0 < len e)
    (h : t.val = len e) : edgeChart a b e t = .vertex (b e) := by
  simp [edgeChart,h,hl.ne']

theorem edgeChart_interior (e : E) (t : Icc (0:ℝ) (len e)) (ht : 0 < t.val)
    (htl : t.val < len e) :
    edgeChart a b e t = .interior e t.val ht htl := by simp [edgeChart,ht.ne',htl.ne]

theorem edgeChart_cover (x : EdgePoint V E len) :
    (∃ v : V, x = .vertex v) ∨ ∃ e t, x = edgeChart a b e t := by
  cases x with
  | vertex v => exact Or.inl ⟨v,rfl⟩
  | interior e t ht htl =>
    let u : Icc (0:ℝ) (len e) := ⟨t,ht.le,htl.le⟩
    exact Or.inr ⟨e,u,(edgeChart_interior a b e u ht htl).symm⟩

inductive SegmentPosition {l : ℝ} (t : Icc (0:ℝ) l) : Prop where
  | zero (h : t.val = 0)
  | length (h : t.val = l)
  | interior (h : 0 < t.val) (hl : t.val < l)

theorem segment_position {l : ℝ} (t : Icc (0:ℝ) l) : SegmentPosition t := by
  by_cases h0 : t.val = 0
  · exact .zero h0
  by_cases hL : t.val = l
  · exact .length hL
  exact .interior (lt_of_le_of_ne t.property.1 (Ne.symm h0))
    (lt_of_le_of_ne t.property.2 hL)

variable [MetricSpace V]

theorem edgeChart_route (e : E) (hl : 0 < len e) (he : dist (a e) (b e) ≤ len e)
    (s t : Icc (0:ℝ) (len e)) :
    ∃ r : Route (edgeChart a b e s) (edgeChart a b e t), r.cost a b ≤ |s.val-t.val| := by
  rcases segment_position s with hs | hs | ⟨hs,hsl⟩
  · rw [edgeChart_zero a b e s hs]
    rcases segment_position t with ht | ht | ⟨ht,htl⟩
    · rw [edgeChart_zero a b e t ht]
      exact ⟨.via false false,by simp [Route.cost,port,access,hs,ht]⟩
    · rw [edgeChart_length a b e t hl ht]
      exact ⟨.via false false,by simpa [Route.cost,port,access,hs,ht,abs_of_pos hl] using he⟩
    · rw [edgeChart_interior a b e t ht htl]
      exact ⟨.via false false,by simp [Route.cost,port,access,hs,abs_of_pos ht]⟩
  · rw [edgeChart_length a b e s hl hs]
    rcases segment_position t with ht | ht | ⟨ht,htl⟩
    · rw [edgeChart_zero a b e t ht]
      exact ⟨.via false false,by simpa [Route.cost,port,access,hs,ht,abs_of_pos hl,dist_comm] using he⟩
    · rw [edgeChart_length a b e t hl ht]
      exact ⟨.via false false,by simp [Route.cost,port,access,hs,ht]⟩
    · rw [edgeChart_interior a b e t ht htl]
      exact ⟨.via false true,by simp [Route.cost,port,access,hs,abs_of_pos (sub_pos.mpr htl)]⟩
  · rw [edgeChart_interior a b e s hs hsl]
    rcases segment_position t with ht | ht | ⟨ht,htl⟩
    · rw [edgeChart_zero a b e t ht]
      exact ⟨.via false false,by simp [Route.cost,port,access,ht,abs_of_pos hs]⟩
    · rw [edgeChart_length a b e t hl ht]
      refine ⟨.via true false,?_⟩
      simp only [Route.cost,port,access,dist_self,add_zero,ht,abs_of_neg (sub_neg.mpr hsl)]
      linarith
    · rw [edgeChart_interior a b e t ht htl]
      exact ⟨.direct e s.val t.val hs hsl ht htl,le_rfl⟩

end
end FarmerJohnson.CK.EdgePoint
#print axioms FarmerJohnson.CK.EdgePoint.edgeChart_zero
#print axioms FarmerJohnson.CK.EdgePoint.edgeChart_length
#print axioms FarmerJohnson.CK.EdgePoint.edgeChart_interior
#print axioms FarmerJohnson.CK.EdgePoint.edgeChart_cover
#print axioms FarmerJohnson.CK.EdgePoint.segment_position
#print axioms FarmerJohnson.CK.EdgePoint.edgeChart_route
