import RosWeightedGaussTransferTail
open Finset MeasureTheory ProbabilityTheory
namespace RosWeighted
noncomputable section

theorem rosGaussianRealBeta_pos (p : ℝ) (hp : 0 < p) : 0 < rosGaussianRealBeta p := by
  have hnonneg : 0 ≤ rosGaussianRealBeta p := integral_nonneg fun z => Real.rpow_nonneg (norm_nonneg _) _
  by_contra! hh
  have hzero : rosGaussianRealBeta p = 0 := le_antisymm hh hnonneg
  have hz := (integral_eq_zero_iff_of_nonneg (μ := rosGaussianReal 1) (f := fun z : ℝ => ‖z‖^p)
    (fun z => Real.rpow_nonneg (norm_nonneg _) _) (rosGaussianReal_integrable_rpow 1 p (by norm_num) hp.le)).mp hzero
  have h1 : ∀ᵐ z ∂rosGaussianReal 1, z = 0 := by
    filter_upwards [hz] with z hz'
    by_contra hn
    have hpos := Real.rpow_pos_of_pos (norm_pos_iff.mpr hn) p
    simp only [Pi.zero_apply] at hz'
    exact hpos.ne' hz'
  have hchar := rosGaussianReal_char 1 1 (by norm_num)
  have hconst : (∫ z, Complex.exp (((1*z:ℝ):ℂ)*Complex.I) ∂rosGaussianReal 1) = 1 := by
    rw [integral_congr_ae (g := fun _ => (1:ℂ)) ?_,integral_const]
    · simp
    · filter_upwards [h1] with z hz'
      simp [hz']
  rw [hconst] at hchar
  have hre := congrArg Complex.re hchar
  simp only [Complex.one_re,Complex.ofReal_re,one_pow,mul_one,norm_one] at hre
  have hlt := Real.exp_lt_one_iff.mpr (show -(1:ℝ)/2 < 0 by norm_num)
  linarith

theorem rosGaussianComplexBeta_pos (p : ℝ) (hp : 0 < p) : 0 < rosGaussianComplexBeta p := by
  have hnonneg : 0 ≤ rosGaussianComplexBeta p := integral_nonneg fun z => Real.rpow_nonneg (norm_nonneg _) _
  by_contra! hh
  have hzero : rosGaussianComplexBeta p = 0 := le_antisymm hh hnonneg
  have hz := (integral_eq_zero_iff_of_nonneg (μ := rosGaussianComplex 1) (f := fun z : ℂ => ‖z‖^p)
    (fun z => Real.rpow_nonneg (norm_nonneg _) _) (rosGaussianComplex_integrable_rpow 1 p (by norm_num) hp.le)).mp hzero
  have h1 : ∀ᵐ z ∂rosGaussianComplex 1, z = 0 := by
    filter_upwards [hz] with z hz'
    by_contra hn
    have hpos := Real.rpow_pos_of_pos (norm_pos_iff.mpr hn) p
    simp only [Pi.zero_apply] at hz'
    exact hpos.ne' hz'
  have hchar := rosGaussianComplex_char 1 1 (by norm_num)
  have hconst : (∫ z, Complex.exp ((((1:ℂ)*z).re:ℂ)*Complex.I) ∂rosGaussianComplex 1) = 1 := by
    rw [integral_congr_ae (g := fun _ => (1:ℂ)) ?_,integral_const]
    · simp
    · filter_upwards [h1] with z hz'
      simp [hz']
  rw [hconst] at hchar
  have hre := congrArg Complex.re hchar
  simp only [Complex.one_re,Complex.ofReal_re,one_pow,mul_one,norm_one] at hre
  have hlt := Real.exp_lt_one_iff.mpr (show -(1:ℝ)/4 < 0 by norm_num)
  linarith

#print axioms rosGaussianRealBeta_pos
#print axioms rosGaussianComplexBeta_pos
end
end RosWeighted
