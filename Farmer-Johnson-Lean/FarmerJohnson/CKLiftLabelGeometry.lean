import FarmerJohnson.CKLiftEdgeModel
open scoped NNReal
namespace FarmerJohnson.CK
noncomputable section
variable {S : Type*} [MetricSpace S] [Fintype S] {n : ℕ}
variable (P : PermutationLift S n) (δ ε : ℝ)
variable (he : 0<ε) (hw : ∀ u v : LiftVertex S n, ε ≤ liftWeight δ u v)
variable (hc : (liftGraph n P).Preconnected)

def liftRealizationVertex (v : LiftVertex S n) : LiftRealization P δ := EdgePoint.vertex v

theorem liftRealization_vertex_dist (u v : LiftVertex S n) :
    letI := liftRealizationMetric P δ ε he hw hc
    dist (liftRealizationVertex P δ u) (liftRealizationVertex P δ v) =
      weightedDist (G:=liftGraph n P) (liftWeight δ) u v := by
  letI := liftVertexMetric P δ ε he hw hc
  exact EdgePoint.metricDist_vertex (liftEdgeStart P) (liftEdgeEnd P) u v

theorem liftRealization_adj_dist {u v : LiftVertex S n} (hadj : liftAdj n P u v) :
    letI := liftRealizationMetric P δ ε he hw hc
    dist (liftRealizationVertex P δ u) (liftRealizationVertex P δ v) ≤ liftWeight δ u v := by
  letI := liftRealizationMetric P δ ε he hw hc
  rw [liftRealization_vertex_dist P δ ε he hw hc]
  exact weightedDist_adj_le (G:=liftGraph n P) (liftWeight δ) ε he (fun u v _ => hw u v) hadj

theorem liftRealization_vertical_dist (x : S) (u v : LiftFiber n)
    (hadj : verticalAdj n P x u v) :
    letI := liftRealizationMetric P δ ε he hw hc
    dist (liftRealizationVertex P δ (x,u)) (liftRealizationVertex P δ (x,v)) ≤ δ := by
  letI := liftRealizationMetric P δ ε he hw hc
  have h := liftRealization_adj_dist P δ ε he hw hc ((verticalAdj_iff_lift n P x u v).mp hadj)
  simpa [liftWeight] using h

def liftMatchingOrId (x y : S) : LiftFiber n ≃ LiftFiber n := by
  classical
  exact if x = y then Equiv.refl _ else horizontalMatching n P x y

theorem liftRealization_horizontal_dist (x y : S) (u : LiftFiber n) :
    letI := liftRealizationMetric P δ ε he hw hc
    dist (liftRealizationVertex P δ (x,u))
      (liftRealizationVertex P δ (y, liftMatchingOrId P x y u)) ≤ dist x y := by
  classical
  letI := liftRealizationMetric P δ ε he hw hc
  by_cases hxy : x = y
  · subst y
    simp [liftMatchingOrId]
  · have h := liftRealization_adj_dist P δ ε he hw hc (matching_is_edge n P x y hxy u)
    simpa [liftWeight,liftMatchingOrId,hxy] using h

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

def liftRealizationLabel (lab : S → X) : LiftRealization P δ → X :=
  EdgePoint.graphLabel (liftEdgeStart P) (liftEdgeEnd P) (fun v => lab v.1)

theorem liftRealizationLabel_vertex (lab : S → X) (v : LiftVertex S n) :
    liftRealizationLabel P δ lab (liftRealizationVertex P δ v) = lab v.1 := rfl

theorem liftRealizationLabel_bound (lab : S → X) (B : ℝ) (hB : ∀ x, ‖lab x‖ ≤ B)
    (z : LiftRealization P δ) : ‖liftRealizationLabel P δ lab z‖ ≤ B :=
  EdgePoint.graphLabel_norm_le (liftEdgeStart P) (liftEdgeEnd P) (fun v => lab v.1) B (fun v => hB v.1) z

theorem liftRealizationLabel_lipschitz (lab : S → X) (hl : LipschitzWith 1 lab) (hδ : 0≤δ) :
    letI := liftRealizationMetric P δ ε he hw hc
    LipschitzWith 1 (liftRealizationLabel P δ lab) := by
  letI := liftVertexMetric P δ ε he hw hc
  have h : LipschitzWith 1 (fun v : LiftVertex S n => lab v.1) := by
    apply LipschitzWith.of_dist_le_mul
    intro u v
    rw [NNReal.coe_one,one_mul]
    exact (show dist (lab u.1) (lab v.1) ≤ dist u.1 v.1 by simpa using hl.dist_le_mul u.1 v.1).trans
      (weightedDist_label (G:=liftGraph n P) (liftWeight δ) hc Prod.fst (fun a b _ => liftWeight_ge_label δ hδ a b) u v)
  exact EdgePoint.graphLabel_lipschitz (liftEdgeStart P) (liftEdgeEnd P)
    (liftEdge_dist_le P δ ε he hw hc) (fun v => lab v.1) h
end
end FarmerJohnson.CK
#print axioms FarmerJohnson.CK.liftRealization_vertex_dist
#print axioms FarmerJohnson.CK.liftRealization_adj_dist
#print axioms FarmerJohnson.CK.liftRealization_vertical_dist
#print axioms FarmerJohnson.CK.liftRealization_horizontal_dist
#print axioms FarmerJohnson.CK.liftRealizationLabel_vertex
#print axioms FarmerJohnson.CK.liftRealizationLabel_bound
#print axioms FarmerJohnson.CK.liftRealizationLabel_lipschitz
