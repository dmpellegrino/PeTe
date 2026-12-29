import ScaleC
namespace TypicalBH
open Real Topology Filter

theorem scaleF {n : ℕ} (hn : 2 ≤ n) :
    Tendsto (fun m : ℕ => ((n^m:ℕ):ℝ)^(1/(2*(m:ℝ)))) atTop (𝓝 (√n)) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℕ)] with m hm
  have hp : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  rw [Nat.cast_pow, ← Real.rpow_natCast, ← Real.rpow_mul hp.le, Real.sqrt_eq_rpow,
    show (m:ℝ) * (1/(2*(m:ℝ))) = 1/2 by field_simp]

theorem constF {n : ℕ} (hn : 2 ≤ n) :
    √(n:ℝ) / √(((n:ℝ)-1)/2) = √(2*(n:ℝ)/(n-1)) := by
  have h : (2:ℝ) ≤ n := by exact_mod_cast hn
  rw [← Real.sqrt_div (by positivity), div_div_eq_mul_div, mul_comm (n:ℝ) 2]

#print axioms scaleF
#print axioms constF
end TypicalBH
