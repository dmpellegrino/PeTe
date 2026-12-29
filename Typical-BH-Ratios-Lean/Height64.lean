import GrowthC
namespace TypicalBH
open Real Filter

theorem uniformHeight64 {P : ℝ → Prop} (hp : ∀ᶠ H in atTop, P H) :
    ∀ᶠ m : ℕ in atTop, ∀ n : ℕ, (log m)^2 ≤ n → 2 ≤ n ∧ P (height m n) := by
  obtain ⟨B,hB⟩ := eventually_atTop.1 hp
  have h : Tendsto (fun m : ℕ => log m) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop (2 : ℕ), h.eventually (eventually_ge_atTop 2),
    h.eventually (eventually_ge_atTop (2*B))] with m hm h2 h3
  intro n hn
  have hn' : (2:ℝ) ≤ n := by nlinarith
  have hn2 : 2 ≤ n := by exact_mod_cast hn'
  refine ⟨hn2, hB _ (le_trans ?_ (heightGrowth hm hn2).1)⟩
  nlinarith [mul_nonneg (sub_nonneg.mpr hn') (show 0 ≤ log m by linarith)]

#print axioms uniformHeight64
end TypicalBH
