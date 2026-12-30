import StripBound
noncomputable section
namespace Helson
open Real Set MeasureTheory intervalIntegral

theorem strip_variation {f g : ℝ → ℝ} (hg : Continuous g)
    (hf : ∀ x, HasDerivAt f (g x) x) {a b t : ℝ} (ht : t ∈ Icc a b)
    (ha : f a = 0) (hb : f b = 0) (hm : 1 ≤ f t) :
    2 ≤ ∫ x in a..b, |g x| := by
  have h₁ := integral_mono_on (μ := volume) ht.1 (hg.intervalIntegrable a t)
    (hg.abs.intervalIntegrable a t) (fun x _ => le_abs_self (g x))
  have h₂ := integral_mono_on (μ := volume) ht.2 (hg.neg.intervalIntegrable t b)
    (hg.abs.intervalIntegrable t b) (fun x _ => neg_le_abs (g x))
  rw [integral_eq_sub_of_hasDerivAt (fun x _ => hf x) (hg.intervalIntegrable a t),ha] at h₁
  rw [intervalIntegral.integral_neg,integral_eq_sub_of_hasDerivAt (fun x _ => hf x)
    (hg.intervalIntegrable t b),hb] at h₂
  rw [← integral_add_adjacent_intervals (hg.abs.intervalIntegrable a t)
    (hg.abs.intervalIntegrable t b)]
  linarith

theorem strip_slice {f g v : ℝ → ℝ} (hg : Continuous g) (hv : Continuous v)
    (hf : ∀ x, HasDerivAt f (g x) x) {a b t : ℝ} (ht : t ∈ Icc a b)
    (ha : f a = 0) (hb : f b = 0) (hm : 1 ≤ f t)
    {r d y : ℝ} (hd : 0 < d) (hy : y ∈ Icc ((stripSlope r-1)/d) ((stripSlope r+1)/d)) :
    2*√(1-(stripSlope r-d*y)^2) + (stripSlope r-d*y)*(∫ x in a..b, v x) ≤
      ∫ x in a..b, √(g x^2+v x^2) := by
  let z := stripSlope r-d*y
  let w := √(1-z^2)
  have h := integral_mono_on (μ := volume) (ht.1.trans ht.2)
    (((continuous_const (y := w) |>.mul hg.abs).add (continuous_const (y := z) |>.mul hv)).intervalIntegrable a b)
    (((hg.pow 2).add (hv.pow 2)).sqrt.intervalIntegrable a b)
    (fun x _ => strip_pointwise hd hy (g x) (v x))
  rw [integral_add ((continuous_const (y := w) |>.mul hg.abs).intervalIntegrable a b)
    ((continuous_const (y := z) |>.mul hv).intervalIntegrable a b),intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul] at h
  rw [mul_comm (2:ℝ)]
  exact le_trans (add_le_add (mul_le_mul_of_nonneg_left (strip_variation hg hf ht ha hb hm) (Real.sqrt_nonneg _)) le_rfl) h

#print axioms strip_variation
#print axioms strip_slice
end Helson
