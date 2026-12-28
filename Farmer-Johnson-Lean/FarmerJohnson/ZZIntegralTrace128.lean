import FarmerJohnson.IntegralDerivativeTrace
import FarmerJohnson.ZZRealGrothendieck

/-! The actual derivative trace bound is unconditional: the finite
real Grothendieck constant 128 has been proved in the project. -/
namespace FarmerJohnson.IntegralBlock
open GrothTrace
noncomputable section
variable {S : Type*} [Fintype S] {d : ℕ}

/-- The true Euclidean derivative trace of Q∘F∘R obeys the
dimension-dependent bound with an explicit absolute constant. -/
theorem euclideanCompose_trace_bound128
    (v : S → Fin d → ℝ) (δ : ℝ) (hδ : 0 < δ)
    (F : (SignCube d → ℝ) → GraphTarget v δ) (L : NNReal) (hLip : LipschitzWith L F)
    (x : L2Vec d) (hF : DifferentiableAt ℝ F (signRCLM d x))
    (hd : 0 < d) (hv : ∀ i, euclideanSq (v i) ≤ 1) :
    |LinearMap.trace ℝ (L2Vec d) (fderiv ℝ (euclideanCompose v δ F) x).toLinearMap| ≤
      256*(L:ℝ)*Real.sqrt d/δ := by
  have H := euclideanCompose_trace_bound v δ hδ F L hLip x hF 128 (by norm_num)
    (FarmerJohnson.GrothProof.finiteGrothendieckBound128 d) hd hv
  norm_num at H
  exact H

end
end FarmerJohnson.IntegralBlock
#print axioms FarmerJohnson.IntegralBlock.euclideanCompose_trace_bound128
