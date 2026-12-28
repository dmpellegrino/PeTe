import FarmerJohnson.CKPortSide
import FarmerJohnson.CKMaxInsertFourPoint

/-! Transfer four-point from a set of vertices to all realized points
whose two ports lie in that set. The route identities on same-edge
and opposite-side points are the precise inputs. -/
open Set
namespace FarmerJohnson.CK.EdgePoint
noncomputable section
variable {V E : Type*} {len : E → ℝ} [MetricSpace V]
variable (a b : E → V)

def portRegion (U : Set V) : Set (EdgePoint V E len) :=
  {x | ∀ i, port a b x i ∈ U}

def vertexRegion (U : Set V) : Set (EdgePoint V E len) :=
  EdgePoint.vertex '' U

omit [MetricSpace V] in
theorem vertexRegion_subset_portRegion (U : Set V) :
    vertexRegion (E:=E) (len:=len) U ⊆ portRegion a b U := by
  rintro _ ⟨v,hv,rfl⟩ i
  exact hv

theorem fourPoint_portRegion (U : Set V)
    (he : ∀ e, dist (a e) (b e) ≤ len e)
    (hbase : letI := edgeMetric a b he; FourPointOn (vertexRegion (E:=E) (len:=len) U))
    (hlen : ∀ e, a e∈U → b e∈U → dist (a e) (b e) = len e)
    (hside : ∀ e, a e∈U → b e∈U → ∀ x∈portRegion (len:=len) a b U,
      (∀ r (hr : 0<r) (hrl : r<len e), x ≠ .interior e r hr hrl) →
      ((∀ j, dist (b e) (port a b x j) = len e + dist (a e) (port a b x j)) ∨
       (∀ j, dist (a e) (port a b x j) = len e + dist (b e) (port a b x j)))) :
    letI := edgeMetric a b he
    FourPointOn (portRegion (len:=len) a b U) := by
  classical
  letI := edgeMetric a b he
  apply fourPoint_extend_max (vertexRegion (E:=E) (len:=len) U) (portRegion (len:=len) a b U) hbase
    (vertexRegion_subset_portRegion a b U)
  intro p hp hps
  cases p with
  | vertex v =>
    exact (hps ⟨v,hp false,rfl⟩).elim
  | interior e t ht htl =>
    have ha : a e∈U := hp false
    have hb : b e∈U := hp true
    refine ⟨.vertex (a e),⟨a e,ha,rfl⟩,.vertex (b e),⟨b e,hb,rfl⟩,t,len e-t,?_⟩
    intro x hx _
    change metricDist a b (.interior e t ht htl) x =
      max (metricDist a b (.vertex (a e)) x-t) (metricDist a b (.vertex (b e)) x-(len e-t))
    by_cases H : ∃ r, ∃ hr : 0<r, ∃ hrl : r<len e, x = .interior e r hr hrl
    · obtain ⟨r,hr,hrl,rfl⟩ := H
      exact interior_max_same a b he e t r ht htl hr hrl (hlen e ha hb)
    · exact interior_max_side a b he e t ht htl x
        (hside e ha hb x hx (fun r hr hrl hxr => H ⟨r,hr,hrl,hxr⟩))

end
end FarmerJohnson.CK.EdgePoint
#print axioms FarmerJohnson.CK.EdgePoint.vertexRegion_subset_portRegion
#print axioms FarmerJohnson.CK.EdgePoint.fourPoint_portRegion
