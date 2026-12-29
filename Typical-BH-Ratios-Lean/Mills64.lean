import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace TypicalBH
open Filter Real

theorem mills64 {x ε : ℝ} (hx : 0 < x) (he : 0 < ε) :
    ∀ᶠ H : ℝ in atTop, let t := x*√(2*H);
      exp (-((x^2+ε)*H)) ≤ t/(1+t^2)*((√(2*π))⁻¹ * exp (-(t^2)/2)) := by
  have ht : Tendsto (fun H : ℝ => x * √(2*H)) atTop atTop :=
    (tendsto_sqrt_atTop.comp (tendsto_id.const_mul_atTop (by norm_num : (0:ℝ)<2))).const_mul_atTop hx
  filter_upwards [eventually_gt_atTop 0, ht.eventually (eventually_ge_atTop 1),
    ht.eventually (eventually_ge_atTop (12*x^2/ε))] with H hH ht1 ht2
  intro t
  change 1 ≤ t at ht1
  change 12*x^2/ε ≤ t at ht2
  have tp : 0 < t := by linarith
  have ts : t^2 = 2*x^2*H := by unfold t; rw [mul_pow, sq_sqrt (by positivity)]; ring
  have hpi : √(2*π) ≤ 3 := by
    nlinarith [sq_sqrt (by positivity : 0 ≤ 2*π), pi_le_four]
  have h6 : 6*t ≤ exp (ε*H) := by
    have hs := mul_le_mul_of_nonneg_right ((div_le_iff₀ he).mp ht2) tp.le
    rw [mul_assoc t ε t, mul_comm ε, ← mul_assoc t t ε, ← sq, ts] at hs
    have h : 6*t ≤ ε*H := by
      apply le_of_mul_le_mul_left _ (by positivity : 0 < 2*x^2)
      linarith only [hs]
    linarith [add_one_le_exp (ε*H)]
  have hb : exp (-(ε*H)) ≤ t/(1+t^2)*(√(2*π))⁻¹ := by
    rw [exp_neg, ← one_div, ← div_eq_mul_inv, div_div,
      div_le_div_iff₀ (exp_pos _) (by positivity)]
    have h1 : 1 + t^2 ≤ 2*t^2 := by nlinarith
    have h2 := mul_le_mul h1 hpi (sqrt_nonneg _) (by positivity)
    linarith only [h2, mul_le_mul_of_nonneg_left h6 tp.le]
  rw [show -((x^2+ε)*H) = -(ε*H) + -(t^2)/2 by linarith only [ts], exp_add, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right hb (exp_pos _).le

#print axioms mills64
end TypicalBH
