import GrowthC
import EntropyC

namespace TypicalBH
open Filter Real Topology

theorem asymGrid {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, ∀ n : ℕ, 2 ≤ n →
      ((n:ℝ)-1)*Real.log (10*Real.log m) ≤ ε*height m n ∧ (n:ℝ) ≤ height m n := by
  have h : Tendsto (fun m : ℕ => log m) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have h' : Tendsto (fun m : ℕ => √(10*log m)) atTop atTop :=
    tendsto_sqrt_atTop.comp (h.const_mul_atTop (by norm_num))
  filter_upwards [h.eventually (eventually_ge_atTop 4),
    h'.eventually (eventually_ge_atTop (40/ε)), eventually_ge_atTop 2] with m hm ht hm2
  intro n hn
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hp : 0 < 10*log m := by linarith
  have hs : 0 < √(10*log m) := by positivity
  have hh := log_le_sub_one_of_pos hs
  rw [log_sqrt hp.le] at hh
  have hb := mul_le_mul_of_nonneg_right ((div_le_iff₀ he).mp ht) hs.le
  rw [mul_assoc, mul_comm ε, ← mul_assoc, ← sq, sq_sqrt hp.le] at hb
  have hu : log (10 * log m) ≤ ε * log m / 2 := by linarith
  have lo := (heightGrowth hm2 hn).1
  constructor
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left lo he.le)
    linarith only [mul_le_mul_of_nonneg_left hu (by linarith : 0 ≤ (n:ℝ)-1)]
  · refine le_trans ?_ lo
    nlinarith

#print axioms asymGrid
end TypicalBH

