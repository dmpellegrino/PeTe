import AsymGrid

namespace TypicalBH
open Filter Topology Real

theorem tailScale {x ε : ℝ} (hx : 1 < x) (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ m : ℕ in atTop, ∀ n : ℕ, 2 ≤ n →
      let H := height m n
      let s := x * √H / (1+32/log m)
      (1+δ)*H ≤ s^2 ∧ 3*exp ((1+δ)*H - s^2) ≤ exp (-(x^2-1-ε)*H) := by
  let δ := min ((x^2-1)/2) (ε/3)
  have hd : 0 < δ := lt_min (by nlinarith) (by linarith)
  have hdx : 2*δ ≤ x^2-1 := by linarith [show δ ≤ (x^2-1)/2 from min_le_left _ _]
  have hde : 3*δ ≤ ε := by linarith [show δ ≤ ε/3 from min_le_right _ _]
  refine ⟨δ, hd, ?_⟩
  have ht : Tendsto (fun m : ℕ => log m) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have h0 : Tendsto (fun m : ℕ => 32/log m) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ht
  have h1 : Tendsto (fun m : ℕ => x^2/(1+32/log m)^2) atTop (𝓝 (x^2)) := by
    simpa [Pi.div_def] using (tendsto_const_nhds (x := x^2)).div ((h0.const_add 1).pow 2) (by norm_num)
  filter_upwards [eventually_ge_atTop 2, ht.eventually (eventually_ge_atTop (2*log 3/δ)),
    h1.eventually (lt_mem_nhds (show x^2-δ < x^2 by linarith))]
    with m hm ht' hs
  intro n hn H s
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hp : 0 < log m := log_pos (by exact_mod_cast (show 1 < m by omega))
  have hh : log m / 2 ≤ H := by
    refine le_trans ?_ (heightGrowth hm hn).1
    nlinarith
  have hH : 0 ≤ H := by linarith
  have hc : log 3 ≤ δ*H := by
    nlinarith [mul_le_mul_of_nonneg_left hh hd.le, (div_le_iff₀ hd).mp ht']
  have hb : (x^2-δ)*H ≤ s^2 := by
    unfold s
    rw [div_pow, mul_pow, sq_sqrt hH, mul_div_right_comm]
    exact mul_le_mul_of_nonneg_right (le_of_lt hs) hH
  constructor
  · exact (mul_le_mul_of_nonneg_right (by linarith : 1+δ ≤ x^2-δ) hH).trans hb
  · rw [← exp_log (by norm_num : (0:ℝ) < 3), ← exp_add, exp_le_exp]
    linarith only [hc, hb, mul_le_mul_of_nonneg_right hde hH]

#print axioms tailScale
end TypicalBH

