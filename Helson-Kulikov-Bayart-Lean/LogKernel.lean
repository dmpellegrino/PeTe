import DiskRotation
noncomputable section
namespace Helson
open MeasureTheory Set Real

def logKernel (x s : ℝ) := exp (-s) * (1-exp (x*(-s))) / s

theorem log_kernel {x : ℝ} (hx : 0 ≤ x) :
    IntegrableOn (logKernel x) (Ioi 0) ∧
    (∫ s in Ioi (0:ℝ), logKernel x s) = log (1+x) := by
  let μ := (volume : Measure ℝ).restrict (Ioc 1 (1+x))
  let ν := (volume : Measure ℝ).restrict (Ioi 0)
  let f := fun z : ℝ × ℝ => exp (-z.1*z.2)
  have h1 : (1:ℝ) ≤ 1+x := by linarith
  have h0 : 0 ∉ uIcc (1:ℝ) (1+x) := by rw [uIcc_of_le h1]; simp
  have hi : Integrable (fun r => 1/r) μ := by
    exact (continuousOn_const.div continuousOn_id (fun r hr => (zero_lt_one.trans_le hr.1).ne') :
      ContinuousOn (fun r : ℝ => 1/r) (Icc 1 (1+x))).integrableOn_compact
      isCompact_Icc |>.mono_set Ioc_subset_Icc_self
  have he : ∀ᵐ r ∂μ, (∫ s, f (r,s) ∂ν) = 1/r := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    have hp : 0 < r := zero_lt_one.trans hr.1
    change (∫ s in Ioi (0:ℝ), exp (-r*s)) = _
    rw [integral_exp_mul_Ioi (neg_neg_of_pos hp) 0]
    simp
  have hf : Integrable f (μ.prod ν) := by
    apply (integrable_prod_iff (by unfold f; fun_prop : Continuous f).aestronglyMeasurable).mpr
    constructor
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
      exact integrableOn_exp_mul_Ioi (neg_neg_of_pos (zero_lt_one.trans hr.1)) 0
    apply hi.congr
    filter_upwards [he] with r hr
    rw [← hr]
    simp [f,Real.norm_eq_abs,abs_of_pos]
  have hs : ∀ᵐ s ∂ν, (∫ r, f (r,s) ∂μ) = logKernel x s := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s h
    have hp : 0 < s := h
    change (∫ r in Ioc (1:ℝ) (1+x), exp (-r*s)) = _
    simp_rw [show ∀ r : ℝ, -r*s = -s*r by intro r; ring]
    rw [← intervalIntegral.integral_of_le h1,intervalIntegral.integral_comp_mul_left exp
      (neg_ne_zero.mpr hp.ne'),integral_exp,smul_eq_mul,mul_one,
      show -s*(1+x) = -s+x*(-s) by ring,exp_add,logKernel]
    rw [← neg_inv,neg_mul,← div_eq_inv_mul,← neg_div]
    ring
  refine ⟨hf.integral_prod_right.congr hs,?_⟩
  rw [← integral_congr_ae hs,← integral_prod_symm f hf,integral_prod f hf,
    integral_congr_ae he]
  change (∫ r in Ioc (1:ℝ) (1+x), 1/r) = _
  rw [← intervalIntegral.integral_of_le h1,integral_one_div h0,div_one]

#print axioms log_kernel
end Helson
