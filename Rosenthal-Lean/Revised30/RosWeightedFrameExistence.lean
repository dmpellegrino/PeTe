import RosWeightedFramePointwise
import RosWeightedFrameDimension
import RosWeightedFrameComplex
open Finset
namespace RosWeighted
noncomputable section

/-- The optimal real Euclidean frame has dyadic length O(k^(p/2)),
exact normalized L² and a uniform normalized Lp bound. -/
theorem RosenthalV48_frame_real (p : ℝ) (hp : 2 < p) :
    ∃ A C : ℝ, 0 < A ∧ 0 ≤ C ∧ EuclideanFrame p ℝ A C := by
  obtain ⟨D,c,hD,hc,hpnt⟩ := frame_sign_pointwise p hp
  obtain ⟨A,hA,hsize⟩ := frame_probability_budget p c hp hc
  let B := D^(1/p)
  have hB : 0 ≤ B := Real.rpow_nonneg hD.le _
  refine ⟨A, (16*B/15)^p/(1/3)^p, hA,by positivity,?_⟩
  apply frame_from_pointwise_probability p A B hp hB
  intro k hk
  obtain ⟨L,hL,hLp,hcost,hbudget⟩ := hsize k hk
  refine ⟨L,hL,hcost,(Fin L → (Fin k → Bool)),inferInstance,inferInstance,inferInstance,
    frameSignMatrix,?_⟩
  intro u hu
  exact (hpnt k L hLp u hu).trans hbudget

theorem RosenthalV48_frame_complex (p : ℝ) (hp : 2 < p) :
    ∃ A C : ℝ, 0 < A ∧ 0 ≤ C ∧ EuclideanFrame p ℂ A C := by
  obtain ⟨A,C,hA,hC,hframe⟩ := RosenthalV48_frame_real p hp
  exact ⟨A,2^p*2*C,hA,by positivity,frame_complexification p A C hp hC hframe⟩

#print axioms RosenthalV48_frame_real
#print axioms RosenthalV48_frame_complex
end
end RosWeighted
