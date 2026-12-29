import AsymGrid
namespace TypicalBH
open Filter Real Topology

theorem meanScale {ε : ℝ} (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ m : ℕ in atTop, ∀ n : ℕ, 2 ≤ n →
      (1 + 32 / Real.log m) * (Real.sqrt ((1+δ)*height m n) + 3) ≤
      (1+ε)*Real.sqrt (height m n) := by
  refine ⟨ε, he, ?_⟩
  have h : Tendsto (fun m : ℕ => log m) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have h' : Tendsto (fun m : ℕ => √(log m / 2)) atTop atTop :=
    tendsto_sqrt_atTop.comp (h.atTop_div_const (by norm_num))
  have ht : Tendsto (fun m : ℕ => (1 + 32 / log m) * (√(1+ε) + 3 / √(log m / 2)))
      atTop (𝓝 (√(1+ε))) := by
    simpa using ((tendsto_const_nhds (x := (1:ℝ))).add
      ((tendsto_const_nhds (x := (32:ℝ))).div_atTop h)).mul
      ((tendsto_const_nhds (x := √(1+ε))).add ((tendsto_const_nhds (x := (3:ℝ))).div_atTop h'))
  have he' : √(1+ε) < 1+ε := by
    nlinarith [sq_sqrt (by positivity : 0 ≤ 1+ε)]
  filter_upwards [ht.eventually (gt_mem_nhds he'), eventually_ge_atTop 2,
    h.eventually (eventually_ge_atTop 1)] with m ht' hm hl
  intro n hn
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hlog : 0 < log m := by linarith
  have hlo : log m / 2 ≤ height m n := by
    refine le_trans ?_ (heightGrowth hm hn).1
    nlinarith
  have hpos : 0 < √(log m / 2) := by positivity
  have hle : 3 ≤ 3 / √(log m / 2) * √(height m n) := by
    simpa only [div_mul_cancel₀ _ hpos.ne'] using mul_le_mul_of_nonneg_left (sqrt_le_sqrt hlo)
      (by positivity : 0 ≤ 3 / √(log m / 2))
  rw [sqrt_mul (by positivity : 0 ≤ 1+ε)]
  refine le_trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl hle) (by positivity)) ?_
  rw [← add_mul, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right ht'.le (sqrt_nonneg _)

#print axioms meanScale
end TypicalBH

