import CutRadii

noncomputable section
namespace Helson

theorem second_peak {p r δ M x y : ℝ} (hp : 1 < p) (hu : p ≤ 2) (hr : 0 < r)
    (hs : r ≤ 1/32) (hd : δ ≤ r^4) (hx : x^2 ≤ 4*δ) (hy : y^2 ≤ 4*(1-M))
    (h : 3*r ≤ x+y) : M ≤ threshold p r := by
  have hx' : x ≤ 2*r^2 := by
    have hsq : x^2 ≤ (2*r^2)^2 := by linarith
    nlinarith [sq_nonneg r]
  have hx'' : x ≤ r/16 := by nlinarith
  have hy' : 47*r/16 ≤ y := by linarith
  refine le_trans ?_ (threshold_bounds hp hu (show r^2 ≤ 1 by nlinarith)).1
  nlinarith [pow_le_pow_left₀ (by positivity) hy' 2]

theorem second_peak_delta {δ M x y d : ℝ} (hx : x^2 ≤ 4*δ) (hy : y^2 ≤ 4*(1-M))
    (hd : 0 ≤ d) (h : d ≤ x+y) : d^2 ≤ 8*(δ+1-M) := by
  linarith [pow_le_pow_left₀ hd h 2, sq_nonneg (x-y)]

#print axioms second_peak
#print axioms second_peak_delta
end Helson
