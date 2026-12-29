import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

namespace TypicalBH
open Real

lemma largeLogFour : 7/6 ≤ log 4 := by
  have h (x : ℝ) (hx : 0 < x) : 1 - 1/x ≤ log x := by
    have hh := log_le_sub_one_of_pos (inv_pos.mpr hx)
    rw [log_inv] at hh
    rw [one_div]; linarith
  have h2 : 7/12 ≤ log 2 := by
    rw [show (2:ℝ) = 4/3 * (3/2) by norm_num, log_mul (by norm_num) (by norm_num)]
    linarith [h (4/3) (by norm_num), h (3/2) (by norm_num)]
  rw [show (4:ℝ) = 2*2 by norm_num, log_mul (by norm_num) (by norm_num)]
  linarith

theorem largeLevel {m : ℕ} {D ε L : ℝ} (hm : 460 ≤ m) (hd : 1710 ≤ D)
    (he : 0 < ε) (hs : 10240000 / (16129 * ε^2 * log 4) ≤ (m:ℝ))
    (hl : L = (m:ℝ) * log 4 * D / 256) :
    1000 ≤ L ∧ ((4:ℝ)^m)⁻¹ ≤ 1/1024 ∧ 2*√D/ε ≤ 127/100 * √L := by
  have mp : (460:ℝ) ≤ m := by exact_mod_cast hm
  have lp : 0 < log 4 := by linarith [largeLogFour]
  have dp : 0 < D := by linarith
  have lo : 1000 ≤ L := by
    rw [hl]
    nlinarith only [mul_le_mul (mul_le_mul mp largeLogFour (by norm_num) (by linarith))
      hd (by norm_num) (by positivity)]
  refine ⟨lo, ?_, ?_⟩
  · rw [← one_div]
    apply one_div_le_one_div_of_le (by norm_num)
    exact (show (1024:ℝ) ≤ 4^5 by norm_num).trans
      (pow_le_pow_right₀ (by norm_num) (show 5 ≤ m by omega))
  · rw [div_le_iff₀ he]
    have ln : 0 ≤ L := by linarith
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, sq_sqrt dp.le, mul_pow, mul_pow, sq_sqrt ln, hl]
    rw [div_le_iff₀ (by positivity)] at hs
    linarith only [mul_le_mul_of_nonneg_right hs dp.le]

theorem largeExponents {m : ℕ} {D L : ℝ} (hm : 460 ≤ m) (hd : 1710 ≤ D)
    (hl : L = (m:ℝ) * log 4 * D / 256) :
    D/1710 * (4:ℝ)^m ≤ L/(3200*((4:ℝ)^m)⁻¹) ∧
    D/1710 * (4:ℝ)^m ≤ exp (3*L/20) := by
  have mp : (460:ℝ) ≤ m := by exact_mod_cast hm
  have ht : 500 ≤ (m:ℝ) * log 4 := by nlinarith [largeLogFour]
  have dp : 0 < D := by linarith
  constructor
  · rw [div_mul_eq_div_div, div_inv_eq_mul]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    rw [hl]; nlinarith [mul_le_mul_of_nonneg_right ht dp.le]
  · rw [← log_le_log_iff (by positivity) (exp_pos _), log_mul (by positivity) (by positivity),
        log_pow, log_exp, hl]
    have h := log_le_sub_one_of_pos (by positivity : 0 < D/1710)
    linarith only [h, ht, hd, mul_nonneg (sub_nonneg.mpr ht) (sub_nonneg.mpr hd)]

theorem largeConclusion {m : ℕ} {D L p : ℝ} (hm : 460 ≤ m) (hd : 1710 ≤ D)
    (hl : L = (m:ℝ) * log 4 * D / 256)
    (hp : p ≤ 2 * (exp (-(L/(3200*((4:ℝ)^m)⁻¹))) + exp (-exp (3*L/20)))) :
    p ≤ 4 * exp (-(D/1710 * (4:ℝ)^m)) := by
  obtain ⟨ha,hb⟩ := largeExponents hm hd hl
  linarith only [hp, exp_le_exp.mpr (neg_le_neg ha), exp_le_exp.mpr (neg_le_neg hb)]

#print axioms largeLevel
#print axioms largeExponents
#print axioms largeConclusion
end TypicalBH

