import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace TypicalBH
open Filter Real Topology

theorem low64 {y η ε : ℝ} (hy : y^2+η < 1-η) (he : 0 < ε) :
    ∀ᶠ H : ℝ in atTop, ∀ (M : ℕ) (q : ℝ), exp ((1-η)*H) ≤ M →
      exp (-((y^2+η)*H)) ≤ q → q ≤ 1 → exp (-H)+(1-q)^M ≤ ε := by
  let u := fun H : ℝ => exp (((1-η)-(y^2+η))*H)
  have ht : Tendsto u atTop atTop :=
    tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop (sub_pos.mpr hy))
  have hl : Tendsto (fun H : ℝ => exp (-H) + exp (-(u H))) atTop (𝓝 0) := by
    simpa using (tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).add
      (tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp ht))
  filter_upwards [hl.eventually (gt_mem_nhds he)] with H hH
  intro M q hM hq hq1
  have h : u H ≤ M * q := by
    unfold u
    rw [sub_mul, sub_eq_add_neg, exp_add]
    exact mul_le_mul hM hq (exp_pos _).le (Nat.cast_nonneg M)
  refine le_trans (add_le_add le_rfl ?_) hH.le
  calc
    _ ≤ exp (-q)^M := pow_le_pow_left₀ (sub_nonneg.mpr hq1)
      (by linarith [add_one_le_exp (-q)]) M
    _ ≤ exp (-(u H)) := by rw [← exp_nat_mul, mul_neg]; exact exp_le_exp.mpr (neg_le_neg h)

#print axioms low64
end TypicalBH
