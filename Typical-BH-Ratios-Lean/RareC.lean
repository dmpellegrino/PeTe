import GrowthC

namespace TypicalBH
open Filter Real

theorem rareC {r A : ℝ} (hr : 0 < r) (hr1 : r < 1) :
    ∀ᶠ m : ℕ in atTop, ∀ n : ℕ, 2 ≤ n →
      2*r^(full m n).card ≤ exp (-A*height m n) := by
  have hlog : log r < 0 := log_neg hr hr1
  have ht : Tendsto (fun m : ℕ => √(m:ℝ)/4) atTop atTop :=
    (tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).atTop_div_const (by norm_num)
  have hl : Tendsto (fun m : ℕ => log m) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually (eventually_ge_atTop ((A+1)/(-log r))),
    hl.eventually (eventually_ge_atTop 2), eventually_ge_atTop 2] with m h0 hm' hm
  intro n hn
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hH : 1 ≤ height m n := by
    refine le_trans ?_ (heightGrowth hm hn).1
    nlinarith
  have hp : 0 < height m n := by linarith
  have hN : (A+1)/(-log r) ≤ ((full m n).card:ℝ) / height m n := by
    refine h0.trans (le_trans ?_ (fullHeightRatio hm hn))
    have hm0 : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m by omega)
    have h := log_le_sub_one_of_pos (sqrt_pos.mpr hm0)
    rw [log_sqrt hm0.le] at h
    rw [div_le_div_iff₀ (by norm_num) (by linarith)]
    nlinarith [sq_sqrt hm0.le, mul_le_mul_of_nonneg_left h (sqrt_nonneg (m:ℝ))]
  rw [div_le_div_iff₀ (neg_pos.mpr hlog) hp] at hN
  rw [← log_le_log_iff (by positivity) (exp_pos _), log_exp, log_mul (by norm_num)
    (by positivity), log_pow]
  linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
#print axioms rareC
end TypicalBH
