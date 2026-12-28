import FarmerJohnson.CKLiftLabelGeometry
import FarmerJohnson.CKExpansionReindex
import FarmerJohnson.CKGraphAvailability
namespace FarmerJohnson.CK
noncomputable section

variable {S X : Type*} [MetricSpace S] [Fintype S] [NormedAddCommGroup X] [NormedSpace ℝ X]
variable {n : ℕ} (P : PermutationLift S n) (δ ε h a B : ℝ)
variable (he : 0<ε) (hw : ∀ u v : LiftVertex S n, ε ≤ liftWeight δ u v)
variable (hc : (liftGraph n P).Preconnected)
variable (lab : S → X) (hl : LipschitzWith 1 lab) (hB : ∀ x, ‖lab x‖ ≤ B)
variable (hδ : 0 ≤ δ) (hn : 0 < n) (hexp : ∀ x, fiberExpanded P x h)

include hl hB hδ hn hexp in
theorem lift_metricGraphRealization
    (htree : letI := liftRealizationMetric P δ ε he hw hc
      ∀ g : LiftRealization P δ, MetricTreeAxioms (Metric.closedBall g a)) :
    letI := liftRealizationMetric P δ ε he hw hc
    Nonempty (MetricGraphRealization lab (LiftRealization P δ) a δ (1+h/3) B) := by
  letI := liftRealizationMetric P δ ε he hw hc
  let e := numberedLiftFiber n
  refine ⟨{
    m := 4*n
    mpos := by omega
    vertex := fun x u => liftRealizationVertex P δ (x,e u)
    b := liftRealizationLabel P δ lab
    bLip := liftRealizationLabel_lipschitz P δ ε he hw hc lab hl hδ
    bBound := liftRealizationLabel_bound P δ lab B hB
    vertex_value := fun x u => liftRealizationLabel_vertex P δ lab (x,e u)
    localTrees := htree
    adj := fun x u v => verticalAdj n P x (e u) (e v)
    vertical := fun x u v h => liftRealization_vertical_dist P δ ε he hw hc x (e u) (e v) h
    matching := fun x y => e.trans ((liftMatchingOrId P x y).trans e.symm)
    horizontal := ?_
    expansion := fun x => numbered_fiber_expansion P x h (hexp x)
  }⟩
  intro x y v
  simp only [Equiv.trans_apply,Equiv.apply_symm_apply]
  exact liftRealization_horizontal_dist P δ ε he hw hc x y (e v)

end
end FarmerJohnson.CK
#print axioms FarmerJohnson.CK.lift_metricGraphRealization
