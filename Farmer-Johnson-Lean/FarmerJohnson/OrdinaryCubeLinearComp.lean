import FarmerJohnson.OrdinaryMetricCube

/-! The ordinary cube bounds pass to a composition with a bounded
linear map with the precise factor given by its operator norm. -/
noncomputable section
open scoped BigOperators
namespace FarmerJohnson.WeightedInterpolation

variable {X Y Z J : Type*} [Fintype J]
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]

theorem ordinaryCubePoweredBound_comp (U : X →ₗ[ℝ] Y) (B : Z →L[ℝ] X)
    (p C : ℝ) (hp : 0 < p) (hC : 0 ≤ C)
    (hOrd : OrdinaryCubePoweredBound J U p (C^p)) :
    OrdinaryCubePoweredBound J (U.comp B.toLinearMap) p ((C*‖B‖)^p) := by
  intro I inst A hA a ha x y
  by_cases hB : ‖B‖=0
  · have hb : B=0 := norm_eq_zero.mp hB
    change (∑ j, a j*Real.rpow ‖U (B (A (x j)))-U (B (A (y j)))‖ p) ≤ _
    simp [hb,hB,Real.zero_rpow hp.ne']
  · have hs : 0<‖B‖ := lt_of_le_of_ne (norm_nonneg B) (Ne.symm hB)
    let A' : (I → Bool) → X := fun z => ‖B‖⁻¹ • B (A z)
    have hA' z v : ‖A' z-A' v‖ ≤ CubeInvariant.hammingDist z v := by
      unfold A'
      rw [← smul_sub,← map_sub,norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr hs.le)]
      calc
        _ ≤ ‖B‖⁻¹*(‖B‖*‖A z-A v‖) := mul_le_mul_of_nonneg_left (B.le_opNorm _) (inv_nonneg.mpr hs.le)
        _ = ‖A z-A v‖ := by rw [← mul_assoc,inv_mul_cancel₀ hs.ne',one_mul]
        _ ≤ _ := hA z v
    have ho := hOrd I A' hA' a ha x y
    have hscale z : U (B (A z)) = ‖B‖ • U (A' z) := by
      simp only [A',map_smul,smul_smul,mul_inv_cancel₀ hs.ne',one_smul]
    have hsum : (∑ j, a j*Real.rpow ‖U (B (A (x j)))-U (B (A (y j)))‖ p) =
        ‖B‖^p * ∑ j, a j*Real.rpow ‖U (A' (x j))-U (A' (y j))‖ p := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j hj
      rw [hscale (x j),hscale (y j),← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_nonneg hs.le]
      change a j*(‖B‖*‖U (A' (x j))-U (A' (y j))‖)^p =
        ‖B‖^p*(a j*‖U (A' (x j))-U (A' (y j))‖^p)
      rw [Real.mul_rpow hs.le (norm_nonneg _)]
      ring
    change (∑ j, a j*Real.rpow ‖U (B (A (x j)))-U (B (A (y j)))‖ p) ≤ _
    rw [hsum,Real.mul_rpow hC hs.le]
    exact (mul_le_mul_of_nonneg_left ho (Real.rpow_nonneg hs.le p)).trans (by ring_nf; rfl)

end FarmerJohnson.WeightedInterpolation
end

#print axioms FarmerJohnson.WeightedInterpolation.ordinaryCubePoweredBound_comp
