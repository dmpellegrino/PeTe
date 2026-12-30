import Interior

noncomputable section
namespace Helson

theorem local_square {δ C r V g H R : ℝ} (hd : 0 ≤ δ) (hc : 1 ≤ C) (hr : 0 < r)
    (hs : C*r ≤ 1/1024) (small : δ ≤ r^4) (hv : 0 ≤ V) (hv' : V ≤ 1)
    (hg : g = 1-δ+H+R) (hh : |H| ≤ C*Real.sqrt δ*(3*r)^2)
    (hR : 0 ≤ R) (hr' : R ≤ C*δ*(3*r)) :
    g ≤ 1-δ/2+H ∧ (V*g - V)^2 ≤ δ*r^2/1024 := by
  have hr1 : r ≤ 1/1024 := (le_mul_of_one_le_left hr.le hc).trans hs
  have hb : R ≤ δ/2 := by linarith [mul_le_mul_of_nonneg_left hs hd]
  refine ⟨by linarith, ?_⟩
  have hroot : Real.sqrt δ ≤ r^2 := by
    rw [Real.sqrt_le_iff]
    exact ⟨sq_nonneg _, by linarith⟩
  have hx : 0 ≤ Real.sqrt δ*r := mul_nonneg (Real.sqrt_nonneg _) hr.le
  have hd1 : δ ≤ Real.sqrt δ*r/1024 := by
    have h := hroot.trans (by linarith [mul_le_mul_of_nonneg_left hr1 hr.le] : r^2 ≤ r/1024)
    linarith [mul_le_mul_of_nonneg_left h (Real.sqrt_nonneg δ), Real.sq_sqrt hd]
  have hh1 : |H| ≤ 9*(Real.sqrt δ*r)/1024 := by
    linarith [mul_le_mul_of_nonneg_left hs hx]
  have hg1 : |g-1| ≤ Real.sqrt δ*r/32 := by
    obtain ⟨hl, hu⟩ := abs_le.mp hh1
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hvg : |V*g - V| ≤ Real.sqrt δ*r/32 := by
    rw [← mul_sub_one, abs_mul, abs_of_nonneg hv]
    exact (mul_le_of_le_one_left (abs_nonneg _) hv').trans hg1
  have hsq := pow_le_pow_left₀ (abs_nonneg _) hvg 2
  rwa [sq_abs, div_pow, mul_pow, Real.sq_sqrt hd, show (32:ℝ)^2 = 1024 by norm_num] at hsq

theorem outer_small {δ C r : ℝ} (hd : 0 ≤ δ) (hc : 1 ≤ C) (hr : 0 < r)
    (hs : δ ≤ r^4/C^2) : C * Real.sqrt δ ≤ r^2 := by
  have hc0 : 0 < C := zero_lt_one.trans_le hc
  have hsq : (C * Real.sqrt δ)^2 ≤ (r^2)^2 := by
    rw [mul_pow, Real.sq_sqrt hd, mul_comm, ← pow_mul]
    exact (le_div_iff₀ (pow_pos hc0 2)).mp hs
  exact le_of_sq_le_sq hsq (pow_pos hr 2).le

#print axioms local_square
#print axioms outer_small
end Helson
