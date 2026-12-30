import StripPrimitive
noncomputable section
namespace Helson
open Real

theorem strip_parameters {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    ∃ r d : ℝ, 0 < r ∧ r < 1 ∧ 0 < d ∧
      (stripSlope r-1)/d = a ∧ (stripSlope r+1)/d = b := by
  have hb := ha.trans hab
  have hs := Real.sqrt_lt_sqrt ha.le hab
  have hp := Real.sqrt_pos.mpr ha
  let r := (√b-√a)/(√b+√a)
  have hr : 0 < r := div_pos (sub_pos.mpr hs) (by positivity)
  have hu : r < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  have hd := sub_pos.mpr hab
  have he : stripSlope r = (a+b)/(b-a) := by
    rw [stripSlope,div_eq_div_iff (by positivity) hd.ne']
    unfold r
    field_simp
    rw [← Real.sq_sqrt ha.le, ← Real.sq_sqrt hb.le, Real.sqrt_sq hp.le,
      Real.sqrt_sq (Real.sqrt_nonneg b)]
    ring
  refine ⟨r,2/(b-a),hr,hu,by positivity,?_,?_⟩ <;> rw [he] <;> field_simp <;> ring

theorem strip_profile {r A : ℝ} (hr : 0 < r) (hA : 0 ≤ A) :
    2 * √(A*(1+A)) ≤ 2 * stripSlope r * A + r := by
  have h := sq_nonneg (√A-r*√(1+A))
  rw [sub_sq,mul_pow,Real.sq_sqrt hA,Real.sq_sqrt (by linarith : 0 ≤ 1+A)] at h
  rw [Real.sqrt_mul hA, stripSlope]
  field_simp
  rw [le_div_iff₀ (by positivity)]
  linarith only [h]

#print axioms strip_parameters
#print axioms strip_profile
end Helson
