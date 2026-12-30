import ConnectedRotation
noncomputable section
namespace Helson
open Real Set

def stripSlope (r : ℝ) := (1+r^2)/(2*r)
def stripPrimitive (r x : ℝ) :=
  r*x - sin x + ((1-r^2)/r) * arctan (r*sin x/(1+r*cos x))

theorem stripSlope_gt {r : ℝ} (hr : 0 < r) (hu : r < 1) : 1 < stripSlope r := by
  rw [stripSlope,lt_div_iff₀ (by positivity)]
  nlinarith [sq_pos_of_pos (sub_pos.mpr hu)]

theorem strip_angle {r s c : ℝ} (hr : 0 < r) (hu : r < 1)
    (ht : s^2+c^2 = 1) (hc : -1 ≤ c) :
    1 / (1 + (r*s/(1+r*c))^2) *
      ((r*c*(1+r*c) - r*s*(r*(-s))) / (1+r*c)^2) =
      (r*c+r^2)/(1+2*r*c+r^2) := by
  have hd : 0 < 1+r*c := by nlinarith
  have he : (1+r*c)^2 + (r*s)^2 = 1+2*r*c+r^2 := by
    linear_combination r^2*ht
  have hf : 0 < 1+2*r*c+r^2 := by rw [← he]; positivity
  have hg : r*c*(1+r*c) - r*s*(r*(-s)) = r*c+r^2 := by
    linear_combination r^2*ht
  rw [hg,div_pow,show 1 + (r*s)^2/(1+r*c)^2 = (1+2*r*c+r^2)/(1+r*c)^2 by rw [← he,add_div, div_self (by positivity : (1+r*c)^2 ≠ 0)]]
  field_simp
  ring

theorem strip_derivative {r : ℝ} (hr : 0 < r) (hu : r < 1) (x : ℝ) :
    HasDerivAt (stripPrimitive r) (sin x ^ 2 / (stripSlope r + cos x)) x := by
  have hc := neg_one_le_cos x
  have hd : 0 < 1+r*cos x := by nlinarith
  have da := (((hasDerivAt_sin x).const_mul r).div
    (((hasDerivAt_cos x).const_mul r).const_add 1) hd.ne').arctan
  have h := (((hasDerivAt_id' x).const_mul r).sub (hasDerivAt_sin x)).add
    (da.const_mul ((1-r^2)/r))
  rw [strip_angle hr hu (sin_sq_add_cos_sq x) hc, mul_one] at h
  have hs : 0 < stripSlope r + cos x := by linarith [stripSlope_gt hr hu]
  have he : 1+2*r*cos x+r^2 = 2*r*(stripSlope r + cos x) := by
    unfold stripSlope
    field_simp
    ring
  rw [he] at h
  convert h using 1
  rw [show sin x^2 = 1-cos x^2 by linarith [sin_sq_add_cos_sq x]]
  field_simp
  unfold stripSlope
  field_simp
  ring

#print axioms stripSlope_gt
#print axioms strip_angle
#print axioms strip_derivative
end Helson
