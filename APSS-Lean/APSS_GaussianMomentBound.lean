import APSS_GaussianBandNumerics

open MeasureTheory ProbabilityTheory
open scoped BigOperators NNReal
namespace APSS
noncomputable section
set_option maxHeartbeats 1000000

/-- The Gaussian absolute moment is of order sqrt(s), proved from the
one-dimensional Gaussian MGF. This needs no formula for even moments. -/
theorem gaussianMomentFactor_le_two_sqrt {s : ℝ} (hs : 1 ≤ s) :
    gaussianMomentFactor s ≤ 2*Real.sqrt s := by
  let r := Real.sqrt s
  let μ := gaussianReal 0 1
  have hs0 : 0 < s := by linarith
  have hr : 0 < r := Real.sqrt_pos.mpr hs0
  have hr2 : r^2 = s := Real.sq_sqrt hs0.le
  have hpoint (x : ℝ) : |x|^s ≤ r^s*Real.exp (-s)*
      (Real.exp (r*x)+Real.exp (-r*x)) := by
    by_cases hx : |x| = 0
    · rw [hx,Real.zero_rpow hs0.ne']
      positivity
    · have hx0 := lt_of_le_of_ne (abs_nonneg x) (Ne.symm hx)
      have hlog := Real.log_le_sub_one_of_pos (div_pos hx0 hr)
      rw [Real.log_div hx0.ne' hr.ne'] at hlog
      have H := mul_le_mul_of_nonneg_right hlog hs0.le
      have heq : (|x|/r-1)*s = r*|x|-s := by
        rw [← hr2]
        field_simp
      rw [heq] at H
      have hscalar : |x|^s ≤ r^s * Real.exp (r*|x|-s) := by
        rw [Real.rpow_def_of_pos hx0,Real.rpow_def_of_pos hr,← Real.exp_add]
        exact Real.exp_le_exp.mpr (by linarith)
      refine hscalar.trans ?_
      rw [Real.exp_sub,div_eq_mul_inv,← Real.exp_neg]
      have he : Real.exp (r*|x|) ≤ Real.exp (r*x)+Real.exp (-r*x) := by
        by_cases hx' : 0 ≤ x
        · rw [abs_of_nonneg hx']
          exact le_add_of_nonneg_right (Real.exp_pos _).le
        · rw [abs_of_neg (lt_of_not_ge hx'),mul_neg,← neg_mul]
          exact le_add_of_nonneg_left (Real.exp_pos _).le
      calc
        _ = (r^s * Real.exp (-s))*Real.exp (r*|x|) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left he (by positivity)
  have hi1 : Integrable (fun x => Real.exp (r*x)) μ := integrable_exp_mul_gaussianReal _
  have hi2 : Integrable (fun x => Real.exp (-r*x)) μ := integrable_exp_mul_gaussianReal _
  have hi : Integrable (fun x => |x|^s) μ :=
    integrable_rpow_abs_of_integrable_exp_mul hr.ne' hi1 hi2 hs0.le
  have hmgf (a : ℝ) : (∫ x, Real.exp (a*x) ∂μ) = Real.exp (a^2/2) := by
    have H := mgf_gaussianReal (X := id) (p := μ) (μ := 0) (v := 1) Measure.map_id a
    simpa [mgf] using H
  have H := integral_mono hi ((hi1.add hi2).const_mul (r^s*Real.exp (-s))) hpoint
  rw [integral_const_mul] at H
  simp only [Pi.add_apply] at H
  rw [integral_add hi1 hi2,hmgf r,hmgf (-r),neg_sq,hr2] at H
  have hbound : (∫ x, |x|^s ∂μ) ≤ 2*r^s := by
    refine H.trans ?_
    have he : Real.exp (-s/2) ≤ 1 := by
      simpa using Real.exp_le_exp.mpr (show -s/2 ≤ 0 by linarith)
    calc
      _ = 2*r^s * (Real.exp (-s)*Real.exp (s/2)) := by ring
      _ = 2*r^s * Real.exp (-s/2) := by rw [← Real.exp_add,show -s+s/2 = -s/2 by ring]
      _ ≤ _ := mul_le_of_le_one_right (by positivity) he
  unfold gaussianMomentFactor
  refine (Real.rpow_le_rpow (integral_nonneg fun _ => Real.rpow_nonneg (abs_nonneg _) _) hbound
    (by positivity : 0 ≤ 1/s)).trans ?_
  rw [Real.mul_rpow (by norm_num : 0 ≤ (2:ℝ)) (Real.rpow_nonneg hr.le _),
    ← Real.rpow_mul hr.le,mul_one_div_cancel hs0.ne',Real.rpow_one]
  have hinv : 1/s ≤ (1:ℝ) := (div_le_iff₀ hs0).mpr (by simpa using hs)
  have htwo : (2:ℝ)^(1/s) ≤ 2 := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (by norm_num : 1 ≤ (2:ℝ)) hinv
  exact mul_le_mul_of_nonneg_right htwo hr.le

#print axioms gaussianMomentFactor_le_two_sqrt
end
end APSS
