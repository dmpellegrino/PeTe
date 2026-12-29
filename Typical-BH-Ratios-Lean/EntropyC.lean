import Height
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

namespace TypicalBH
open Real

theorem gridEntropy (m n : ℕ) (hm : 3 ≤ m) (hn : 2 ≤ n) :
    let A := Real.sqrt (((n:ℝ)-1)*m*(m+n)/(n*(n+1):ℝ))
    Real.log (((⌈2*Real.pi/(1/Real.log m/A)⌉₊+1:ℕ)^(n-1):ℕ):ℝ) ≤
      height m n + ((n:ℝ)-1)*Real.log (10*Real.log m) := by
  intro A
  have hm' : (3:ℝ) ≤ m := by exact_mod_cast hm
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  have mp : (0:ℝ) < m := by linarith
  have np : (0:ℝ) < n := by linarith
  have dp : (0:ℝ) < (n:ℝ)-1 := by linarith
  have ap : 0 < A := by unfold A; positivity
  let B := (m:ℝ)+(m:ℝ)^2/n
  have bp : 0 < B := by unfold B; positivity
  have ab : A ≤ √B := by
    apply Real.sqrt_le_sqrt
    rw [show ((n:ℝ)-1)*m*(m+n)/(n*(n+1):ℝ) = B * (((n:ℝ)-1)/(n+1)) by
      unfold B; field_simp; ring]
    exact mul_le_of_le_one_right bp.le ((div_le_one (by positivity)).mpr (by linarith))
  have hlog : 2/3 ≤ log m := by
    have h := log_le_sub_one_of_pos (by norm_num : (0:ℝ)<(3:ℝ)⁻¹)
    rw [log_inv] at h
    linarith [log_le_log (by norm_num : (0:ℝ)<3) hm']
  have lp : 0 < log m := by linarith
  have hb : 3/2 ≤ √B := by
    apply le_of_sq_le_sq _ (sqrt_nonneg _)
    rw [sq_sqrt bp.le]
    unfold B
    linarith [show 0 ≤ (m:ℝ)^2/n by positivity]
  have h1 : 1 ≤ log m * √B := by nlinarith
  let t := 2*π/(1/log m/A)
  have ht : 0 < t := by unfold t; positivity
  have ht' : t ≤ 8 * log m * √B := by
    rw [show t = (2*π) * log m * A by unfold t; field_simp]
    exact mul_le_mul (mul_le_mul_of_nonneg_right (by linarith [pi_le_four]) lp.le)
      ab ap.le (by positivity)
  have hc : ((⌈t⌉₊+1:ℕ):ℝ) ≤ 10 * log m * √B := by
    push_cast
    linarith [Nat.ceil_lt_add_one ht.le]
  rw [Nat.cast_pow, log_pow, Nat.cast_sub (show 1 ≤ n by omega), Nat.cast_one]
  refine (mul_le_mul_of_nonneg_left (log_le_log (by positivity) hc) dp.le).trans_eq ?_
  rw [log_mul (by positivity) (by positivity), log_sqrt bp.le]
  unfold height B
  ring

#print axioms gridEntropy
end TypicalBH

