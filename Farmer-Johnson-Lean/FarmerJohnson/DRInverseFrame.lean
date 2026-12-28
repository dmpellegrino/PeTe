import FarmerJohnson.DRCovariance
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

noncomputable section
open Matrix
open scoped BigOperators Matrix
namespace FarmerJohnson.DR
variable {n k : ℕ}

theorem trace_mul_outer (B : Matrix (Fin n) (Fin n) ℝ) (u : Fin n → ℝ) :
    (B * outer u).trace = quad B u := by
  simp only [Matrix.trace,Matrix.diag,Matrix.mul_apply,outer,vecMulVec_apply,quad,dotProduct,mulVec,
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  ring

theorem inverse_covariance_trace (a : Fin k → Fin n → ℝ) (w : Fin k → ℝ)
    (hA : IsUnit (covariance a w).det) :
    ∑ i, w i * quad (covariance a w)⁻¹ (a i) = (n:ℝ) := by
  let A := covariance a w
  let B := A⁻¹
  calc
    _ = (B*A).trace := by
      change _ = (B * ∑ i, w i • outer (a i)).trace
      rw [Matrix.mul_sum,Matrix.trace_sum]
      apply Finset.sum_congr rfl
      intro i hi
      rw [Matrix.mul_smul,Matrix.trace_smul,smul_eq_mul,trace_mul_outer]
    _ = _ := by rw [nonsing_inv_mul A hA,Matrix.trace_one,Fintype.card_fin]

theorem inverse_covariance_pair (a : Fin k → Fin n → ℝ) (w : Fin k → ℝ)
    (hA : IsUnit (covariance a w).det) (i j : Fin k) :
    (covariance a w)⁻¹ *ᵥ (a i) ⬝ᵥ a j =
      ∑ s, w s * (a s ⬝ᵥ ((covariance a w)⁻¹ *ᵥ a i)) *
        (a s ⬝ᵥ ((covariance a w)⁻¹ *ᵥ a j)) := by
  have H := covariance_bilinear a w ((covariance a w)⁻¹ *ᵥ a i) ((covariance a w)⁻¹ *ᵥ a j)
  rwa [mulVec_mulVec,mul_nonsing_inv (covariance a w) hA,one_mulVec] at H

theorem inverse_covariance_sq_sum (a : Fin k → Fin n → ℝ) (w : Fin k → ℝ)
    (hA : IsUnit (covariance a w).det) (i : Fin k) :
    ∑ s, w s * (a s ⬝ᵥ ((covariance a w)⁻¹ *ᵥ a i))^2 =
      quad (covariance a w)⁻¹ (a i) := by
  unfold quad
  rw [dotProduct_comm (a i),inverse_covariance_pair a w hA i i]
  apply Finset.sum_congr rfl
  intro s hs
  ring

theorem inverse_covariance_cross_bound (hn : 0 < n) (a : Fin k → Fin n → ℝ) (w : Fin k → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hA : IsUnit (covariance a w).det)
    (hq : ∀ i, quad (covariance a w)⁻¹ (a i) ≤ 2*(n:ℝ)) (i j : Fin k) :
    |a j ⬝ᵥ ((covariance a w)⁻¹ *ᵥ a i)| ≤ 2*(n:ℝ) := by
  let u (s : Fin k) := a s ⬝ᵥ ((covariance a w)⁻¹ *ᵥ a i)
  let v (s : Fin k) := a s ⬝ᵥ ((covariance a w)⁻¹ *ᵥ a j)
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun s => Real.sqrt (w s)*u s) (fun s => Real.sqrt (w s)*v s)
  have h1 : (∑ s, Real.sqrt (w s)*u s*(Real.sqrt (w s)*v s)) =
      a j ⬝ᵥ ((covariance a w)⁻¹ *ᵥ a i) := by
    rw [dotProduct_comm (a j) ((covariance a w)⁻¹ *ᵥ a i),inverse_covariance_pair a w hA i j]
    apply Finset.sum_congr rfl
    intro s hs
    change Real.sqrt (w s)*u s*(Real.sqrt (w s)*v s) = w s*u s*v s
    calc
      _ = (Real.sqrt (w s))^2*u s*v s := by ring
      _ = _ := by rw [Real.sq_sqrt (hw s)]
  have h2 : (∑ s, (Real.sqrt (w s)*u s)^2) =
      quad (covariance a w)⁻¹ (a i) := by
    simp_rw [mul_pow,Real.sq_sqrt (hw _)]
    exact inverse_covariance_sq_sum a w hA i
  have h3 : (∑ s, (Real.sqrt (w s)*v s)^2) =
      quad (covariance a w)⁻¹ (a j) := by
    simp_rw [mul_pow,Real.sq_sqrt (hw _)]
    exact inverse_covariance_sq_sum a w hA j
  rw [h1,h2,h3] at h
  have hnonneg (l : Fin k) : 0 ≤ quad (covariance a w)⁻¹ (a l) := by
    rw [← inverse_covariance_sq_sum a w hA l]
    exact Finset.sum_nonneg (fun s _ => mul_nonneg (hw s) (sq_nonneg _))
  have H := h.trans (mul_le_mul (hq i) (hq j) (hnonneg j) (by positivity))
  have hB : 0 ≤ 2*(n:ℝ) := by positivity
  nlinarith [sq_abs (a j ⬝ᵥ ((covariance a w)⁻¹ *ᵥ a i)), abs_nonneg
    (a j ⬝ᵥ ((covariance a w)⁻¹ *ᵥ a i))]

#print axioms FarmerJohnson.DR.trace_mul_outer
#print axioms FarmerJohnson.DR.inverse_covariance_trace
#print axioms FarmerJohnson.DR.inverse_covariance_pair
#print axioms FarmerJohnson.DR.inverse_covariance_sq_sum
#print axioms FarmerJohnson.DR.inverse_covariance_cross_bound
end FarmerJohnson.DR
