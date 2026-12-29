import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace TypicalBH
open Filter Real

theorem lower64 {x ε : ℝ} (hx : 1 < x) (he : 0 < ε) :
    ∀ᶠ H : ℝ in atTop, ∀ (M : ℕ) (q : ℝ),
      exp ((1-ε)*H) ≤ M → exp (-((x^2+ε)*H)) ≤ q → q ≤ 1 →
      exp (-((x^2-1+3*ε)*H)) ≤ 1 - (exp (-((x^2+3*ε)*H)) + (1-q)^M) := by
  filter_upwards [eventually_ge_atTop (0:ℝ), eventually_ge_atTop (log 4 / ε)] with H hH ht
  intro M q hM hq hq1
  let u := exp (-((x^2-1+2*ε)*H))
  have hu : 0 < u := exp_pos _
  have hu1 : u ≤ 1 := exp_le_one_iff.mpr
    (neg_nonpos.mpr (mul_nonneg (by nlinarith) hH))
  have huM : u ≤ M * q := by
    unfold u
    convert! mul_le_mul hM hq (exp_pos _).le (Nat.cast_nonneg M) using 1
    rw [← exp_add]
    congr 1
    ring
  have hp : (1-q)^M ≤ exp (-u) := by
    calc
      _ ≤ exp (-q)^M := pow_le_pow_left₀ (sub_nonneg.mpr hq1)
        (by linarith [add_one_le_exp (-q)]) M
      _ ≤ exp (-u) := by rw [← exp_nat_mul, mul_neg]; exact exp_le_exp.mpr (neg_le_neg huM)
  have hu2 : exp (-u) ≤ 1-u/2 := by
    rw [exp_neg, ← one_div, div_le_iff₀ (exp_pos _)]
    exact le_trans (by nlinarith : 1 ≤ (1-u/2)*(u+1))
      (mul_le_mul_of_nonneg_left (add_one_le_exp _) (by linarith))
  have ht' : exp (-(ε*H)) ≤ 1/4 := by
    rw [exp_neg, ← one_div]
    apply one_div_le_one_div_of_le (by norm_num)
    rw [← log_le_iff_le_exp (by norm_num), mul_comm]
    exact (div_le_iff₀ he).mp ht
  have hb : exp (-((x^2-1+3*ε)*H)) ≤ u/4 := by
    rw [show -((x^2-1+3*ε)*H) = -((x^2-1+2*ε)*H) + -(ε*H) by ring, exp_add]
    exact (mul_le_mul_of_nonneg_left ht' hu.le).trans_eq (by ring)
  have hc : exp (-((x^2+3*ε)*H)) ≤ exp (-((x^2-1+3*ε)*H)) :=
    exp_le_exp.mpr (by linarith)
  linarith

#print axioms lower64
end TypicalBH
