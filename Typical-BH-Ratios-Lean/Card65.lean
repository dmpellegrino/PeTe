import GrowthC
import Mathlib.Data.Nat.Choose.Bounds
namespace TypicalBH
open Filter Real Topology

theorem card65 {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, ∀ n : ℕ, 2 ≤ n → (n:ℝ) < (log m)^2 →
      exp ((1-ε)*height m n) ≤ (full m n).card := by
  have h : Tendsto (fun m : ℕ => log m) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 2,
    (tendsto_sqrt_atTop.comp h).eventually (eventually_ge_atTop (8/ε))]
    with m hm ht
  intro n hn hnm
  have mp : (2:ℝ) ≤ m := by exact_mod_cast hm
  have np : (2:ℝ) ≤ n := by exact_mod_cast hn
  have lp : 0 < log m := log_pos (by linarith)
  have dp : 0 < (n:ℝ)-1 := by linarith
  have mp0 : 0 < (m:ℝ) := by linarith
  have hlog : log ((n:ℝ)-1) ≤ ε/2 * log m := by
    have h1 := log_le_log dp (by linarith : (n:ℝ)-1 ≤ (log m)^2)
    rw [log_pow] at h1
    push_cast at h1
    have h2 := log_le_sub_one_of_pos (sqrt_pos.mpr lp)
    rw [log_sqrt lp.le] at h2
    change 8/ε ≤ √(log m) at ht
    have hb := mul_le_mul_of_nonneg_right ((div_le_iff₀ he).mp ht) (sqrt_nonneg (log m))
    rw [mul_assoc, mul_comm ε, ← mul_assoc, ← sq, sq_sqrt lp.le] at hb
    linarith
  have hh : height m n ≤ ((n:ℝ)-1)*log m := by
    have hu : (m:ℝ) + (m:ℝ)^2/n ≤ (m:ℝ)^2 := by
      have ht' := div_le_div_of_nonneg_left (sq_nonneg (m:ℝ)) (by norm_num : (0:ℝ)<2) np
      nlinarith
    have hb := log_le_log (by positivity) hu
    rw [log_pow] at hb
    push_cast at hb
    unfold height
    linarith only [mul_le_mul_of_nonneg_left hb dp.le]
  have h0 := (heightGrowth hm hn).1
  refine le_trans (b := ((m:ℝ)/((n:ℝ)-1))^(n-1)) ?_ ?_
  · rw [← log_le_log_iff (exp_pos _) (by positivity), log_exp, log_pow,
      log_div mp0.ne' dp.ne', Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
    linarith only [hh, mul_le_mul_of_nonneg_left h0 he.le, mul_le_mul_of_nonneg_left hlog dp.le]
  · rw [full_card m n (by omega), show m+n-1 = m+(n-1) by omega, Nat.choose_symm_add, div_pow]
    have hlow := Nat.pow_le_choose (α := ℝ) (n-1) (m+(n-1))
    rw [show m+(n-1)+1-(n-1) = m+1 by omega] at hlow
    refine le_trans ?_ hlow
    have hfac : ((n-1).factorial:ℝ) ≤ ((n:ℝ)-1)^(n-1) := by
      rw [← Nat.cast_one (R := ℝ), ← Nat.cast_sub (by omega : 1 ≤ n)]
      exact_mod_cast Nat.factorial_le_pow (n-1)
    refine le_trans ?_ (div_le_div_of_nonneg_left (by positivity)
      (by exact_mod_cast Nat.factorial_pos (n-1) : 0 < ((n-1).factorial:ℝ)) hfac)
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ mp0.le (by push_cast; linarith) _) (by positivity)
#print axioms card65
end TypicalBH
