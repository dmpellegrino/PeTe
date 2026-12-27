import RosBinom
import RosExist
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith

namespace RosTail
open Real

/-- log(e n) ≤ a log(e n/a). -/
lemma log_lower (n a : ℕ) (ha : 0 < a) (han : a ≤ n) :
    log (exp 1 * n) ≤ a * log (exp 1 * n / a) := by
  have hA : (1 : ℝ) ≤ a := by exact_mod_cast ha
  have hN : (a : ℝ) ≤ n := by exact_mod_cast han
  have hNa : (1 : ℝ) ≤ n / (a : ℝ) :=
    (one_le_div (by positivity : (0:ℝ) < a)).mpr hN
  have hL : 1 ≤ log (exp 1 * n / a) := by
    rw [mul_div_assoc, log_mul (by positivity) (by positivity), log_exp]
    exact le_add_of_nonneg_right (log_nonneg hNa)
  have he : log (exp 1 * n / a) = log (exp 1 * n) - log a := by
    have hn := ha.trans_le han
    rw [log_div (by positivity) (by positivity)]
  have hx := Real.log_le_sub_one_of_pos (by positivity : (0:ℝ) < a)
  nlinarith [mul_nonneg (sub_nonneg.mpr hA) (sub_nonneg.mpr hL)]

theorem tail (n M b m a r h : ℕ) (τ : ℝ) (hn : n = m*b) (hN : 0<n)
    (hM : 0<M) (ha : 0<a) (han : a≤n) (hr : 0<r) (hh : 0<h)
    (ht : τ = (m:ℝ)*r/a) (ht2 : 2 ≤ Real.log τ)
    (h1 : 12*(a:ℝ)*Real.log (Real.exp 1*n/a) ≤ (r:ℝ)*h*Real.log τ)
    (h2 : 4*Real.log (Real.exp 1*M/h) ≤ (r:ℝ)*Real.log τ) :
    RosExist.bound n M b a r h ≤ 1/(Real.exp 1*n)^2 := by
  have hmb : 0 < m*b := hn ▸ hN
  have hm := Nat.pos_of_mul_pos_right hmb
  have hb := Nat.pos_of_mul_pos_left hmb
  have ht0 : 0 < τ := by rw [ht]; positivity
  have he : ((exp 1 * b / r)^r)^h * ((a:ℝ)/n)^(r*h) = (exp 1 / τ)^(r*h) := by
    rw [← pow_mul, ← mul_pow, ht, hn, Nat.cast_mul]
    congr 1
    field_simp
    ring
  unfold RosExist.bound
  refine le_trans (b := (exp 1 * n / a)^a * ((exp 1 * M / h)^h *
    (((exp 1 * b / r)^r)^h * ((a:ℝ)/n)^(r*h)))) ?_ ?_
  · exact mul_le_mul (RosBinom.choose_le n a hN ha)
      (mul_le_mul (RosBinom.choose_le M h hM hh)
        (mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (by positivity) (RosBinom.choose_le b r hb hr) h)
          (by positivity)) (by positivity) (by positivity)) (by positivity) (by positivity)
  rw [he, ← log_le_log_iff (by positivity) (by positivity),
    log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
    log_pow, log_pow, log_pow, log_div (exp_pos 1).ne' ht0.ne', log_exp,
    log_div one_ne_zero (by positivity), log_one, log_pow, Nat.cast_mul, Nat.cast_ofNat]
  have h3 := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg h : (0:ℝ) ≤ h)
  have h4 := mul_le_mul_of_nonneg_left ht2 (by positivity : (0:ℝ) ≤ (r:ℝ)*h)
  linarith only [h1, h3, h4, log_lower n a ha han]

#print axioms tail
end RosTail
