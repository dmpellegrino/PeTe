import RosWeightedBinomialTail
import Mathlib.Tactic.Linarith
open Finset
namespace RosWeighted

/-- Uniform negative exponent in the large-entry incidence estimate.
Here T = log r, L = log(r/u), and d = 1-2*gamma. -/
theorem incidence_log_decay (p d T L r h C : ℝ)
    (hp : 1 ≤ p) (hd : 0 < d) (hT : 0 ≤ T) (hL : d*T ≤ L)
    (hL4 : 4 ≤ L) (hr : 16*(2+p/d) ≤ r) (hh : 0 ≤ h)
    (hC : 16*(2+(p-1)/d) ≤ C) :
    h*(1+p*T+L) + (r*h/2)*(1+Real.log 2-L) +
      (r*h/C)*(1+(p-1)*T+L) ≤ -(r*h*L/8) := by
  have hLp : 0 ≤ L := by linarith
  have hp0 : 0 ≤ p := by linarith
  have hdiv : T ≤ L/d := (le_div_iff₀ hd).mpr (by nlinarith)
  have hr0 : 0 ≤ r := by
    have : 0 ≤ p/d := div_nonneg hp0 hd.le
    linarith
  have hC0 : 0 < C := by
    have : 0 ≤ (p-1)/d := div_nonneg (by linarith) hd.le
    linarith
  have h1 : 1+p*T+L ≤ (2+p/d)*L := by
    have hm := mul_le_mul_of_nonneg_left hdiv hp0
    calc
      _ ≤ 1+p*(L/d)+L := by linarith
      _ ≤ _ := by
        have he : p*(L/d) = (p/d)*L := by ring
        rw [he]
        nlinarith
  have h2 : 1+Real.log 2-L ≤ -L/2 := by
    have hl : Real.log 2 ≤ 1 := by
      have h := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
      linarith
    linarith
  have h3 : 1+(p-1)*T+L ≤ (2+(p-1)/d)*L := by
    have hm := mul_le_mul_of_nonneg_left hdiv (show 0 ≤ p-1 by linarith)
    calc
      _ ≤ 1+(p-1)*(L/d)+L := by linarith
      _ ≤ _ := by
        have he : (p-1)*(L/d) = ((p-1)/d)*L := by ring
        rw [he]
        nlinarith
  have h1' : h*(1+p*T+L) ≤ r*h*L/16 := by
    calc
      _ ≤ h*((2+p/d)*L) := mul_le_mul_of_nonneg_left h1 hh
      _ ≤ h*((r/16)*L) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (by linarith) hLp) hh
      _ = _ := by ring
  have h2' : (r*h/2)*(1+Real.log 2-L) ≤ -(r*h*L/4) := by
    calc
      _ ≤ (r*h/2)*(-L/2) := mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = _ := by ring
  have h3' : (r*h/C)*(1+(p-1)*T+L) ≤ r*h*L/16 := by
    calc
      _ ≤ (r*h/C)*((2+(p-1)/d)*L) := mul_le_mul_of_nonneg_left h3 (by positivity)
      _ ≤ (r*h/C)*((C/16)*L) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (by linarith) hLp) (by positivity)
      _ = _ := by field_simp; ring
  linarith

#print axioms incidence_log_decay
end RosWeighted
