import FarmerJohnson.RademacherCube
import Mathlib.Analysis.Normed.Lp.PiLp

open scoped BigOperators
namespace FarmerJohnson.IntegralBlock
open Rademacher
noncomputable section
variable {J : Type*} [Fintype J] {n : ℕ}

def weightedL1 (μ : J → ℝ) (x : J → ℝ) : ℝ :=
  ∑ j, μ j * |x j|

/-- The finite weighted L1 cotype-two estimate in first moment form. -/
theorem weightedL1_cotype (μ : J → ℝ) (hμ : ∀ j, 0 ≤ μ j)
    (a : Fin n → J → ℝ) :
    Real.sqrt (∑ i, (weightedL1 μ (a i))^2) ≤
      Real.sqrt 3 * (((2:ℝ)^n)⁻¹ *
        ∑ r : Fin n → Bool, weightedL1 μ (fun j => signedSum (fun i => a i j) r)) := by
  let z (j : J) : PiLp 2 (fun _ : Fin n => ℝ) :=
    (WithLp.equiv 2 (Fin n → ℝ)).symm (fun i => μ j * |a i j|)
  have hsum : ‖∑ j, z j‖ = Real.sqrt (∑ i, (weightedL1 μ (a i))^2) := by
    rw [PiLp.norm_eq_of_L2]
    have he (i : Fin n) : (∑ j, z j) i = weightedL1 μ (a i) := by
      change (∑ j : J, fun k : Fin n => μ j * |a k j|) i = _
      simp [Finset.sum_apply, weightedL1]
    simp_rw [he, Real.norm_eq_abs, sq_abs]
  have hz (j : J) : ‖z j‖ = μ j * Real.sqrt (∑ i, (a i j)^2) := by
    rw [PiLp.norm_eq_of_L2]
    change Real.sqrt (∑ i, (abs (μ j * abs (a i j)))^2) = _
    simp_rw [abs_mul, abs_of_nonneg (hμ j), abs_abs, mul_pow, sq_abs]
    rw [← Finset.mul_sum, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (hμ j)]
  calc
    _ = ‖∑ j, z j‖ := hsum.symm
    _ ≤ ∑ j, ‖z j‖ := norm_sum_le _ _
    _ = ∑ j, μ j * Real.sqrt (∑ i, (a i j)^2) := by simp_rw [hz]
    _ ≤ ∑ j, μ j * (Real.sqrt 3 * cubeAverage (fun i => a i j) abs) := by
      apply Finset.sum_le_sum
      intro j hj
      apply mul_le_mul_of_nonneg_left _ (hμ j)
      have h := cube_first_lower (fun i => a i j)
      have hs : 0 < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
      have hh := (div_le_iff₀ hs).mp h
      linarith
    _ = _ := by
      unfold cubeAverage weightedL1
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro r hr
      apply Finset.sum_congr rfl
      intro j hj
      ring

end
end FarmerJohnson.IntegralBlock

#print axioms FarmerJohnson.IntegralBlock.weightedL1_cotype
