import StripPrimitive
noncomputable section
namespace Helson
open Real Set MeasureTheory

def stripWidth (r d y : ℝ) := √(1-(stripSlope r-d*y)^2)/y

theorem strip_integral {r d : ℝ} (hr : 0 < r) (hu : r < 1) (hd : 0 < d) :
    (∫ y in (stripSlope r-1)/d..(stripSlope r+1)/d, stripWidth r d y) = π*r := by
  let C := stripSlope r
  let f := fun x => (C+cos x)/d
  have hp (x : ℝ) : 0 < C+cos x := by
    unfold C
    linarith [stripSlope_gt hr hu, neg_one_le_cos x]
  have hf (x : ℝ) : HasDerivAt f (-sin x/d) x :=
    ((hasDerivAt_cos x).const_add C).div_const d
  have hg : ContinuousOn (stripWidth r d) (f '' uIcc 0 π) := by
    unfold stripWidth
    apply ContinuousOn.div (by fun_prop) continuousOn_id
    rintro _ ⟨x,_,rfl⟩
    exact (div_pos (hp x) hd).ne'
  have h := intervalIntegral.integral_comp_mul_deriv' (fun x _ => hf x)
    (show ContinuousOn (fun x => -sin x/d) (uIcc 0 π) by fun_prop) hg
  have he (x : ℝ) (hx : x ∈ uIcc 0 π) :
      (stripWidth r d ∘ f) x * (-sin x/d) = -(sin x ^ 2/(C+cos x)) := by
    rw [uIcc_of_le pi_pos.le] at hx
    change √(1-(C-d*((C+cos x)/d))^2)/((C+cos x)/d)*_ = _
    rw [show d*((C+cos x)/d)=C+cos x by field_simp]
    rw [show C-(C+cos x) = -cos x by ring, neg_sq,
      show 1-cos x^2 = sin x^2 by linarith [sin_sq_add_cos_sq x],
      Real.sqrt_sq (sin_nonneg_of_nonneg_of_le_pi hx.1 hx.2)]
    have := hp x
    field_simp
    ring
  have hi : IntervalIntegrable (fun x => sin x^2/(C+cos x)) volume 0 π :=
    ((continuous_sin.pow 2).div (continuous_const.add continuous_cos) (fun x => (hp x).ne')
      ).intervalIntegrable _ _
  rw [intervalIntegral.integral_congr he, intervalIntegral.integral_neg,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => strip_derivative hr hu x) hi] at h
  simp only [f,cos_zero,cos_pi,stripPrimitive,sin_zero,sin_pi,mul_zero,zero_div,arctan_zero,
    sub_zero,add_zero,← sub_eq_add_neg] at h
  rw [intervalIntegral.integral_symm]
  change -(∫ y in (C+1)/d..(C-1)/d, stripWidth r d y) = _
  linarith

#print axioms strip_integral
end Helson
