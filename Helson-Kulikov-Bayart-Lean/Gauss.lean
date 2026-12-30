import Means

noncomputable section
namespace Helson
open MeasureTheory
open scoped Real

theorem gauss_integrable {A : ℝ} (_hA : 0 < A) :
    IntegrableOn (fun t : ℝ => Real.sqrt A * Real.exp (-(A / 1280)*t^2) + Real.exp 4)
      (Set.Icc (-π) π) volume := by
  apply Continuous.integrableOn_Icc
  fun_prop

theorem gauss_average {A : ℝ} (hA : 0 < A) :
    (∫ t in Set.Icc (-π) π, (Real.sqrt A * Real.exp (-(A / 1280)*t^2) + Real.exp 4)) /
      (2*π) ≤ 80 := by
  have hb : 0 < A / 1280 := by positivity
  have hg := (integrable_exp_neg_mul_sq hb).const_mul (Real.sqrt A)
  have hc : IntegrableOn (fun _ : ℝ => Real.exp 4) (Set.Icc (-π) π) volume :=
    continuous_const.integrableOn_Icc
  have he : Real.exp 4 ≤ 60 := by
    have h := pow_le_pow_left₀ (Real.exp_pos 1).le
      (show Real.exp 1 ≤ 11/4 by linarith [Real.exp_one_lt_d9]) 4
    rw [← Real.exp_nat_mul] at h
    norm_num at h
    linarith
  have hg' := setIntegral_le_integral (s := Set.Icc (-π) π) hg
    (Filter.Eventually.of_forall fun t => mul_nonneg (Real.sqrt_nonneg _) (Real.exp_pos _).le)
  rw [integral_const_mul (μ := (volume : Measure ℝ)), integral_gaussian, ← Real.sqrt_mul hA.le,
    show A*(π/(A/1280)) = 1280*π by field_simp; ring] at hg'
  have hs : Real.sqrt (1280*π) ≤ 40*π := by
    apply (Real.sqrt_le_iff).mpr
    exact ⟨by positivity, by nlinarith [Real.pi_gt_three]⟩
  rw [div_le_iff₀ (by positivity : 0 < 2*π), integral_add hg.integrableOn hc, setIntegral_const,
    Real.volume_real_Icc_of_le (by linarith [Real.pi_pos] : -π ≤ π), smul_eq_mul]
  linarith only [hg', hs, mul_le_mul_of_nonneg_left he Real.pi_pos.le]

#print axioms gauss_integrable
#print axioms gauss_average
end Helson
