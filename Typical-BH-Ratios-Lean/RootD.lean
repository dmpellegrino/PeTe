import Full
import FixedRoot
namespace TypicalBH
open Real Filter Topology

theorem rootBoundD {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    ((full m n).card:ℝ)^(1/(2*(m:ℝ))) / √n ≤
    √(exp 1 * (1/(m:ℝ)+1/(n:ℝ))) := by
  have mp : (0:ℝ) < m := by positivity
  have np : (0:ℝ) < n := by positivity
  let b := exp 1 * ((m:ℝ)+n)/m
  have hb : 0 < b := by unfold b; positivity
  have h : ((full m n).card:ℝ) ≤ b^m := by
    rw [full_card _ _ hn]
    refine (Nat.choose_le_pow_div (α := ℝ) m _).trans ?_
    have h1 : ((m+n-1:ℕ):ℝ) ≤ (m:ℝ)+n := by exact_mod_cast Nat.sub_le (m+n) 1
    refine (div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) h1 m)
      (by positivity)).trans ?_
    have h2 := Real.pow_div_factorial_le_exp m mp.le m
    rw [show exp m = exp 1 ^ m by rw [← Real.exp_nat_mul,mul_one]] at h2
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right h2
      (show 0 ≤ (((m:ℝ)+n)/m)^m by positivity) |>.trans_eq ?_)
    · rw [div_pow]; field_simp
    · unfold b; rw [← mul_pow,mul_div_assoc]
  refine (div_le_div_of_nonneg_right (rpow_le_rpow (by positivity) h (by positivity))
    (sqrt_nonneg _)).trans_eq ?_
  rw [← Real.rpow_natCast_mul hb.le,show (m:ℝ)*(1/(2*(m:ℝ))) = 1/2 by field_simp,
    ← Real.sqrt_eq_rpow,← Real.sqrt_div hb.le]
  congr 1
  unfold b
  field_simp
  <;> ring

#print axioms rootBoundD
end TypicalBH
