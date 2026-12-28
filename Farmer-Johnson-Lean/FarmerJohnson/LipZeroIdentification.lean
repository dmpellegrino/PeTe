import FarmerJohnson.LipZeroSpace

/-! The normalized-difference model represents exactly the pointed
Lipschitz functions, with their least Lipschitz constants. -/
open scoped NNReal ENNReal
namespace FarmerJohnson.LipZero
noncomputable section
variable (Y : Type*) [NormedAddCommGroup Y]
set_option synthInstance.maxHeartbeats 120000
set_option maxHeartbeats 1000000

theorem value_ofLipschitz_inverse (u : Lip0Space Y) (K : ℝ≥0)
    (h : LipschitzWith K (value Y u)) :
    ofLipschitz Y (value Y u) K h (value_zero Y u) = u := by
  apply Subtype.ext
  apply Subtype.ext
  funext p
  obtain ⟨f,hf,he⟩ := u.property
  change quotient Y (value Y u) p = u.val p
  rw [he,quotient,quotient,value_of_repr Y u f hf he,value_of_repr Y u f hf he]

theorem lipZero_norm_le_iff (u : Lip0Space Y) (K : ℝ≥0) :
    ‖u‖ ≤ K ↔ LipschitzWith K (value Y u) := by
  constructor
  · intro h
    exact (value_lipschitz Y u).weaken h
  · intro h
    have H := ofLipschitz_norm_le Y (value Y u) K h (value_zero Y u)
    rw [value_ofLipschitz_inverse Y u K h] at H
    exact H

theorem evaluation_isometry : Isometry (evaluation Y) := by
  apply Isometry.of_dist_eq
  intro x y
  apply le_antisymm
  · simpa using (evaluation_lipschitz Y).dist_le_mul x y
  · let f (z : Y) := dist z y-dist 0 y
    have h : LipschitzWith 1 f := by
      apply LipschitzWith.of_dist_le_mul
      intro z w
      rw [NNReal.coe_one,one_mul,Real.dist_eq]
      change |dist z y-dist 0 y-(dist w y-dist 0 y)| ≤ dist z w
      rw [show dist z y-dist 0 y-(dist w y-dist 0 y)=dist z y-dist w y by ring]
      exact abs_dist_sub_le z w y
    have h0 : f 0=0 := sub_self _
    let u := ofLipschitz Y f 1 h h0
    have hu : ‖u‖ ≤ 1 := by simpa using ofLipschitz_norm_le Y f 1 h h0
    have hval : (evaluation Y x-evaluation Y y) u = dist x y := by
      change value Y u x-value Y u y = _
      simp only [u,ofLipschitz_eval,f,dist_self]
      ring
    have hb := (evaluation Y x-evaluation Y y).le_opNorm u
    rw [hval,Real.norm_of_nonneg dist_nonneg] at hb
    rw [dist_eq_norm (evaluation Y x) (evaluation Y y)]
    exact hb.trans ((mul_le_mul_of_nonneg_left hu (norm_nonneg _)).trans_eq (mul_one _))

end
end FarmerJohnson.LipZero
#print axioms FarmerJohnson.LipZero.value_ofLipschitz_inverse
#print axioms FarmerJohnson.LipZero.lipZero_norm_le_iff
#print axioms FarmerJohnson.LipZero.evaluation_isometry
