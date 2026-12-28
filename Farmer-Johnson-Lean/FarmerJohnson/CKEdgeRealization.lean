import FarmerJohnson.CKEdgeCharts
import FarmerJohnson.CKEdgeLabels

/-! The finite metric realization itself is compact, extends vertex
labels by a contraction, and contains its vertices isometrically. -/
open Set
namespace FarmerJohnson.CK.EdgePoint
noncomputable section

variable {V E : Type*} {len : E → ℝ} [MetricSpace V]
variable (a b : E → V)
variable (he : ∀ e, dist (a e) (b e) ≤ len e)

theorem edgeChart_lipschitz (e : E) (hl : 0 < len e) :
    letI := edgeMetric a b he
    LipschitzWith 1 (edgeChart (len := len) a b e) := by
  letI := edgeMetric a b he
  apply LipschitzWith.of_dist_le_mul
  intro s t
  rw [NNReal.coe_one,one_mul]
  change metricDist a b _ _ ≤ dist s.val t.val
  rw [Real.dist_eq]
  obtain ⟨r,hr⟩ := edgeChart_route a b e hl (he e) s t
  exact (metricDist_le_cost a b r).trans hr

theorem edgeCompact [Finite E] [Finite V] (hl : ∀ e, 0 < len e) :
    letI := edgeMetric a b he
    CompactSpace (EdgePoint V E len) := by
  letI := edgeMetric a b he
  exact edge_chart_cover_compact EdgePoint.vertex len (edgeChart a b)
    (fun e => (edgeChart_lipschitz a b he e (hl e)).continuous) (edgeChart_cover a b)

theorem edgeVertex_isometry :
    letI := edgeMetric a b he
    Isometry (EdgePoint.vertex : V → EdgePoint V E len) := by
  letI := edgeMetric a b he
  apply Isometry.of_dist_eq
  exact metricDist_vertex a b

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

theorem graphLabel_lipschitz (lab : V → X) (hlip : LipschitzWith 1 lab) :
    letI := edgeMetric a b he
    LipschitzWith 1 (graphLabel (len := len) a b lab) := by
  letI := edgeMetric a b he
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [NNReal.coe_one,one_mul]
  change dist (graphLabel a b lab x) (graphLabel a b lab y) ≤ metricDist a b x y
  obtain ⟨r,hr⟩ := exists_route_eq a b x y
  rw [← hr]
  exact graphLabel_dist_le_route a b lab (fun v w => by simpa using hlip.dist_le_mul v w) he r

end
end FarmerJohnson.CK.EdgePoint
#print axioms FarmerJohnson.CK.EdgePoint.edgeChart_lipschitz
#print axioms FarmerJohnson.CK.EdgePoint.edgeCompact
#print axioms FarmerJohnson.CK.EdgePoint.edgeVertex_isometry
#print axioms FarmerJohnson.CK.EdgePoint.graphLabel_lipschitz
