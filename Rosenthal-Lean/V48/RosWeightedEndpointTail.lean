import RosWeightedEndpointNumeric
open Finset
namespace RosWeighted
noncomputable section

/-- Row testing, together with the order statistic bound, gives exactly
the tail scale D*s^{-alpha}. -/
theorem endpoint_tail_bound (p D s w L r : ℝ) (hp : 2 < p) (hD : 0 < D)
    (hs : 0 < s) (hw : 0 ≤ w) (hL : 0 ≤ L) (hr : 0 ≤ r)
    (hLbound : L ≤ D*s^(-(p-1)/p)) (hwbound : w ≤ s^(-(1/2-1/p)))
    (hrow : r^2 ≤ D*max (L^(1-2/p)*r^(2/p)) (w*r)) :
    r ≤ D*s^(-(1/2-1/p)) := by
  classical
  let R := D*s^(-(1/2-1/p))
  have hp0 : 0 < p := by linarith
  have h2 : 0 < 2-2/p := by
    have h : 2/p < 1 := (div_lt_one hp0).mpr hp
    linarith
  have h1 : 0 ≤ 1-2/p := by linarith [(div_lt_one hp0).mpr hp]
  have hR : 0 < R := mul_pos hD (Real.rpow_pos_of_pos hs _)
  have hcoeff : D*(D*s^(-(p-1)/p))^(1-2/p)=R^(2-2/p) := by
    unfold R
    rw [Real.mul_rpow hD.le (Real.rpow_nonneg hs.le _),Real.mul_rpow hD.le (Real.rpow_nonneg hs.le _),
      ← Real.rpow_mul hs.le,← Real.rpow_mul hs.le]
    rw [show (-(p-1)/p)*(1-2/p) = -(1/2-1/p)*(2-2/p) by field_simp; ring]
    rw [← mul_assoc]
    have he : D*D^(1-2/p)=D^(2-2/p) := by
      nth_rewrite 1 [← Real.rpow_one D]
      rw [← Real.rpow_add hD]
      congr 1
      ring
    rw [he]
  change r ≤ R
  by_contra! h
  have hr0 : 0 < r := hR.trans h
  have hfirst : D*(L^(1-2/p)*r^(2/p)) < r^2 := by
    have hL' := Real.rpow_le_rpow hL hLbound h1
    have hf : D*L^(1-2/p) ≤ R^(2-2/p) := by
      rw [← hcoeff]
      exact mul_le_mul_of_nonneg_left hL' hD.le
    calc
      _ = (D*L^(1-2/p))*r^(2/p) := by ring
      _ ≤ R^(2-2/p)*r^(2/p) := mul_le_mul_of_nonneg_right hf (Real.rpow_nonneg hr _)
      _ < r^(2-2/p)*r^(2/p) := mul_lt_mul_of_pos_right
        (Real.rpow_lt_rpow hR.le h h2) (Real.rpow_pos_of_pos hr0 _)
      _ = r^2 := by rw [← Real.rpow_add hr0,show 2-2/p+2/p=2 by ring,Real.rpow_two]
  have hsecond : D*(w*r) < r^2 := by
    have h' : D*w ≤ R := mul_le_mul_of_nonneg_left hwbound hD.le
    have h'' := mul_lt_mul_of_pos_right (h'.trans_lt h) hr0
    nlinarith
  rw [mul_max_of_nonneg _ _ hD.le] at hrow
  have hlt := max_lt hfirst hsecond
  exact not_lt_of_ge hrow hlt

/-- The pth powers of the row tail have the B^{-2} scale when s=t²
and B=t^{p/2-1}. -/
theorem endpoint_tail_scale (p D t r : ℝ) (hp : 2 < p) (hD : 0 < D)
    (ht : 0 < t) (hr : 0 ≤ r) (h : r ≤ D*(t^2)^(-(1/2-1/p))) :
    r^p ≤ D^p/(t^(p/2-1))^2 := by
  have hpow := Real.rpow_le_rpow hr h (show 0 ≤ p by linarith)
  rw [Real.mul_rpow hD.le (Real.rpow_nonneg (sq_nonneg t) _),
    ← Real.rpow_mul (sq_nonneg t),← Real.rpow_two t,← Real.rpow_mul ht.le] at hpow
  have he : (2:ℝ)*(-(1/2-1/p)*p) = -(p/2-1)*2 := by field_simp; ring
  rw [he,show -(p/2-1)*2 = -((p/2-1)*2) by ring,Real.rpow_neg ht.le,
    Real.rpow_mul ht.le,Real.rpow_two,← div_eq_mul_inv] at hpow
  exact hpow

#print axioms endpoint_tail_bound
#print axioms endpoint_tail_scale
end
end RosWeighted
