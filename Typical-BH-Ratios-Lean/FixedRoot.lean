import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Ring

namespace TypicalBH
open Filter Topology Real

theorem rootFixed (n : ℕ) (hn : 0 < n) :
    Tendsto (fun m : ℕ => (Nat.choose (m+n-1) m : ℝ)^(1/(2*(m:ℝ)))) atTop (𝓝 1) := by
  have ht : Tendsto (fun m : ℕ => 2*(m:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0:ℝ)<2)
  have hr : Tendsto (fun m : ℕ => log (2*(m:ℝ)) / (2*(m:ℝ))) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp ht
  have hb : Tendsto (fun m : ℕ => exp (((n-1 : ℕ) : ℝ) *
      (log (2*(m:ℝ)) / (2*(m:ℝ))))) atTop (𝓝 1) := by
    simpa using (hr.const_mul ((n-1 : ℕ) : ℝ)).rexp
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hb ?_ ?_
  · filter_upwards with m
    have h : 1 ≤ Nat.choose (m+n-1) m := Nat.choose_pos (by omega)
    exact one_le_rpow (by exact_mod_cast h) (by positivity)
  · filter_upwards [eventually_ge_atTop n] with m hm
    have hm0 : 0 < (m:ℝ) := by exact_mod_cast hn.trans_le hm
    have h : Nat.choose (m+n-1) m ≤ (2*m)^(n-1) := by
      rw [← Nat.choose_symm (by omega : m ≤ m+n-1), show m+n-1-m = n-1 by omega]
      exact (Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_left (by omega) _)
    have h' : (Nat.choose (m+n-1) m : ℝ) ≤ (2*(m:ℝ))^(n-1) := by exact_mod_cast h
    refine (rpow_le_rpow (by positivity) h' (by positivity : 0 ≤ 1/(2*(m:ℝ)))).trans_eq ?_
    rw [rpow_def_of_pos (by positivity), log_pow]
    congr 1
    ring
#print axioms rootFixed
end TypicalBH

