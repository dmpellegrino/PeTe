import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
namespace TypicalBH.Moments
open Real

theorem momentArithmetic {m k : ℕ} {D N p : ℝ} (hN : 0 < N)
    (hD : D ^ m = N) (hk : 64*(k:ℝ) ≤ D)
    (hk' : D ≤ 128*(k:ℝ))
    (h : (((4:ℝ)^m)⁻¹*N)^(2*k) * p ≤ (k:ℝ)^(m*k)*N^k) :
    p ≤ exp (-2 * ((m:ℝ)*log 4*D/256)) := by
  have hu : (64*(k:ℝ))^m ≤ N := (pow_le_pow_left₀ (by positivity) hk m).trans_eq hD
  have hb : p ≤ ((4:ℝ)^(m*k))⁻¹ := by
    apply le_of_mul_le_mul_left _ (by positivity : 0 < (((4:ℝ)^m)⁻¹*N)^(2*k))
    refine h.trans ?_
    rw [pow_mul, pow_mul, pow_mul, ← mul_pow, ← inv_pow ((4:ℝ)^m) k, ← mul_pow]
    apply pow_le_pow_left₀ (by positivity)
    rw [mul_pow] at hu
    have he : (64:ℝ)^m = ((4:ℝ)^m)^2 * (4:ℝ)^m := by
      rw [← pow_succ, ← pow_mul, mul_comm m, pow_mul]; norm_num
    rw [he] at hu
    field_simp
    nlinarith [mul_le_mul_of_nonneg_right hu hN.le]
  refine hb.trans ?_
  have he : (4:ℝ)^(m*k) = exp (((m*k : ℕ) : ℝ) * log 4) := by rw [exp_nat_mul, exp_log (by norm_num)]
  rw [he, ← exp_neg, exp_le_exp]
  push_cast
  nlinarith [mul_le_mul_of_nonneg_left hk' (mul_nonneg (Nat.cast_nonneg m) (log_nonneg (by norm_num : (1:ℝ) ≤ 4)))]
#print axioms momentArithmetic
end TypicalBH.Moments

