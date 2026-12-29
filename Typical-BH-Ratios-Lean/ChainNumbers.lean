import EntropyC

namespace TypicalBH
open Real

theorem chainNumbers {d : ℕ} {r L : ℝ} (hr : 0 < r) (hd : (d:ℝ) ≤ L)
    (hl : 1 ≤ L) (hc : (((⌈2*π/r⌉₊+1)^d : ℕ):ℝ) ≤ exp L) (k : ℕ) :
    let M := fun j : ℕ => ((⌈2*π/(r*(1/2:ℝ)^j)⌉₊+1)^d : ℕ)
    (M k:ℝ) * (M (k+1):ℝ) * exp (-((4*√L*(3/2:ℝ)^k)^2)) ≤ exp (-L)*(1/2:ℝ)^k := by
  intro M
  have hp : 0 < L := by linarith
  have he : 2 ≤ exp 1 := by linarith [add_one_le_exp 1]
  have hM (j : ℕ) : (M j:ℝ) ≤ exp (L + j*L) := by
    have hs : ⌈2*π/(r*(1/2:ℝ)^j)⌉₊ ≤ ⌈2*π/r⌉₊ * 2^j := by
      rw [Nat.ceil_le]
      push_cast
      rw [show 2*π/(r*(1/2:ℝ)^j) = 2*π/r * 2^j by
        rw [one_div, inv_pow, div_mul_eq_div_div, div_inv_eq_mul]]
      exact mul_le_mul_of_nonneg_right (Nat.le_ceil _) (by positivity)
    have hb : M j ≤ (⌈2*π/r⌉₊+1)^d * (2^j)^d := by
      rw [← mul_pow, add_mul, one_mul]
      exact Nat.pow_le_pow_left (Nat.add_le_add hs (Nat.one_le_pow _ _ (by norm_num))) _
    have ht : ((2:ℝ)^j)^d ≤ exp (j*L) := by
      refine (pow_le_pow_left₀ (by positivity) (pow_le_pow_left₀ (by norm_num) he j) d).trans ?_
      rw [← exp_nat_mul, ← exp_nat_mul, mul_one, exp_le_exp, mul_comm]
      exact mul_le_mul_of_nonneg_left hd (by positivity)
    rw [exp_add]
    have hcast := Nat.cast_le (α := ℝ) |>.mpr hb
    rw [Nat.cast_mul, Nat.cast_pow (2^j), Nat.cast_pow 2, Nat.cast_ofNat] at hcast
    exact hcast.trans (mul_le_mul hc ht (by positivity) (exp_pos _).le)
  have hk : (k:ℝ)+1 ≤ ((3/2:ℝ)^k)^2 := by
    rw [← pow_mul, Nat.mul_comm, pow_mul]
    induction k with
    | zero => norm_num
    | succ i ih =>
      rw [pow_succ, Nat.cast_succ]
      nlinarith [Nat.cast_nonneg (α := ℝ) i]
  have hpow : exp (-(k:ℝ)) ≤ (1/2:ℝ)^k := by
    rw [exp_neg, one_div, inv_pow]
    exact inv_anti₀ (by positivity) (by simpa [← exp_nat_mul] using pow_le_pow_left₀ (by norm_num) he k)
  refine (mul_le_mul_of_nonneg_right
    (mul_le_mul (hM k) (hM (k+1)) (by positivity) (exp_pos _).le) (exp_pos _).le).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hpow (exp_pos (-L)).le)
  rw [← exp_add, ← exp_add, ← exp_add, exp_le_exp, mul_pow, mul_pow, sq_sqrt hp.le]
  push_cast
  nlinarith [mul_le_mul_of_nonneg_left hk hp.le, mul_le_mul_of_nonneg_left hl
    (Nat.cast_nonneg (α := ℝ) k)]
#print axioms chainNumbers
end TypicalBH

