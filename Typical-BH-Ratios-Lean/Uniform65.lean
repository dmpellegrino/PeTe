import Ball65

namespace TypicalBH
open Real Filter Torus Radial MeasureTheory ProbabilityTheory Moments
noncomputable section

theorem uniformHeight65 {P : ℝ → Prop} (hp : ∀ᶠ H in atTop, P H) :
    ∀ᶠ m : ℕ in atTop, ∀ n : ℕ, 2 ≤ n → P (height m n) := by
  obtain ⟨B,hB⟩ := eventually_atTop.1 hp
  have h : Tendsto (fun m : ℕ => log m) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop (2 : ℕ), h.eventually (eventually_ge_atTop (2*B))]
    with m hm hl
  intro n hn
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hp : 0 ≤ log m := log_nonneg (by exact_mod_cast (show 1 ≤ m by omega))
  refine hB _ (le_trans ?_ (heightGrowth hm hn).1)
  nlinarith

theorem scalePos65 :
    ∀ᶠ m : ℕ in atTop, ∀ n : ℕ, 2 ≤ n →
      0 < √(((full m n).card:ℝ)*height m n) := by
  filter_upwards [uniformHeight65 (eventually_gt_atTop (0:ℝ))] with m hm
  intro n hn
  let _ : NeZero n := ⟨by omega⟩
  have hN : 0 < ((full m n).card:ℝ) := by rw [← Fintype.card_coe]; positivity
  have hH := hm n hn
  positivity

theorem upperSmall65 {a δ : ℝ} (ha : 0 < a) (hd : 0 < δ) :
    ∀ᶠ m : ℕ in atTop, ∀ n : ℕ, 2 ≤ n → exp (-a*height m n) ≤ δ := by
  apply uniformHeight65 (P := fun H => exp (-a*H) ≤ δ)
  have ht := tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
    (tendsto_id.const_mul_atTop ha))
  simpa only [Function.comp_apply, id_eq, neg_mul] using ht.eventually (ge_mem_nhds hd)

#print axioms uniformHeight65
#print axioms scalePos65
#print axioms upperSmall65
end
end TypicalBH
