import Mills
namespace TypicalBH
open MeasureTheory ProbabilityTheory Real Set
theorem intervalD {t : ℝ} (ht : 0 ≤ t) :
    (gaussianReal 0 1).real {x | |x| ≤ t} ≤ 2*t := by
  rw [show {x : ℝ | |x| ≤ t} = Icc (-t) t by ext x; simp [abs_le],
    Measure.real, gaussianReal_apply_eq_integral _ one_ne_zero,
    ENNReal.toReal_ofReal (integral_nonneg (fun x => gaussianPDFReal_nonneg _ _ x))]
  have h : ∀ x : ℝ, gaussianPDFReal 0 1 x ≤ 1 := by
    intro x
    have h1 : 1 ≤ √(2*π) := Real.one_le_sqrt.mpr (by linarith [Real.two_le_pi])
    have h2 : exp (-(x^2)/2) ≤ 1 := exp_le_one_iff.mpr (by nlinarith)
    simpa [gaussianPDFReal] using mul_le_one₀ (inv_le_one_of_one_le₀ h1) (exp_pos _).le h2
  refine (integral_mono ((integrable_gaussianPDFReal 0 1).restrict)
    (integrableOn_const (C := (1:ℝ)) measure_Icc_lt_top.ne) h).trans_eq ?_
  rw [setIntegral_const,Real.volume_real_Icc,smul_eq_mul,mul_one,max_eq_left (by linarith)]
  ring
#print axioms intervalD
end TypicalBH
