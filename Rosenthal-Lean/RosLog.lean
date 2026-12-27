import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

namespace RosLog
open Real

/-- Entropy estimate for the choice of the set of cardinality a in Lemma 2.1. -/
theorem log_bound {q m b d a r h : ℝ} (hq : 1 < q) (ha : 0 < a) (ham : a ≤ m)
    (hr : Real.exp 2 ≤ r) (hrb : r ≤ b) (hd : b ^ (q - 1) ≤ d)
    (hh : 12 * (2 + 1 / (q - 1)) * (a / r) * (1 + d / r ^ q) ≤ h) :
    Real.log (Real.exp 1 * (m * b) / a) ≤ r * h / (12 * a) * Real.log (m * r / a) := by
  let x := d / r ^ q
  let τ := m * r / a
  have hp := (exp_pos 2).trans_le hr
  have hb := hp.trans_le hrb
  have hm := ha.trans_le ham
  have hd' := (rpow_pos_of_pos hb (q - 1)).trans_le hd
  have hq' := sub_pos.mpr hq
  have hx : 0 < x := div_pos hd' (rpow_pos_of_pos hp q)
  have ht : r ≤ τ := by
    apply (le_div_iff₀ ha).mpr
    rw [mul_comm r a]
    exact mul_le_mul_of_nonneg_right ham hp.le
  have ht' := hp.trans_le ht
  have hlogr := log_le_log hp ht
  have hl : 1 ≤ log τ := by
    have h1 := log_le_log (exp_pos 2) (hr.trans ht)
    rw [log_exp] at h1
    linarith
  have hb' := log_le_log (rpow_pos_of_pos hb _) hd
  rw [log_rpow hb] at hb'
  have hx' : log x = log d - q * log r := by
    unfold x
    rw [log_div hd'.ne' (rpow_pos_of_pos hp _).ne', log_rpow hp]
  have hratio : log (b/r) ≤ (1+x) * log τ / (q-1) := by
    rw [le_div_iff₀ hq', log_div hb.ne' hp.ne']
    linarith [log_le_self hx.le, mul_le_mul_of_nonneg_left hl hx.le]
  have hid : log (exp 1 * (m * b) / a) = 1 + log τ + log (b/r) := by
    rw [show exp 1 * (m * b) / a = exp 1 * τ * (b/r) by unfold τ; field_simp; ring,
      log_mul (mul_pos (exp_pos _) ht').ne' (div_pos hb hp).ne',
      log_mul (exp_pos _).ne' ht'.ne', log_exp]
  have hcoef : (2 + 1/(q-1)) * (1+x) ≤ r*h/(12*a) := by
    rw [le_div_iff₀ (by positivity)]
    calc
      _ = r * (12 * (2 + 1 / (q - 1)) * (a / r) * (1 + x)) := by field_simp; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hh hp.le
  rw [hid]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hcoef (by linarith : 0 ≤ log τ))
  rw [div_eq_mul_inv _ (q-1)] at hratio
  change 1 + log τ + log (b/r) ≤ (2 + 1/(q-1)) * (1+x) * log τ
  rw [one_div]
  linarith [mul_nonneg hx.le (by linarith : 0 ≤ log τ)]

#print axioms log_bound
end RosLog
