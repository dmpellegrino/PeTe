import LaplaceMin

noncomputable section
namespace Helson
open Complex Filter Topology

theorem plane_second {f : ℂ → ℝ} {z : ℂ} (hf : ContDiffAt ℝ 2 f z) (d : ℂ) :
    fderiv ℝ (fderiv ℝ f) z d d = fderiv ℝ (fun w => fderiv ℝ f w d) z d := by
  have hd : DifferentiableAt ℝ (fderiv ℝ f) z :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt le_rfl
  rw [fderiv_clm_apply hd (differentiableAt_const d)]
  simp

theorem analytic_real_dir {H : ℂ → ℂ} {z : ℂ} (h : AnalyticAt ℂ H z) (d : ℂ) :
    fderiv ℝ (fun w => (H w).re) z d = (d * deriv H z).re := by
  have he := reCLM.hasFDerivAt.comp z
    (h.differentiableAt.hasDerivAt.hasFDerivAt.restrictScalars ℝ)
  change fderiv ℝ (reCLM ∘ H) z d = _
  rw [he.fderiv]
  rfl

theorem analytic_real_C2 {H : ℂ → ℂ} {z : ℂ} (h : AnalyticAt ℂ H z) :
    ContDiffAt ℝ 2 (fun w => (H w).re) z :=
  reCLM.contDiff.contDiffAt.comp z (h.contDiffAt.restrict_scalars ℝ)

theorem analytic_real_second {H : ℂ → ℂ} {z : ℂ} (h : AnalyticAt ℂ H z) (d : ℂ) :
    fderiv ℝ (fderiv ℝ (fun w => (H w).re)) z d d =
      (d * (d * deriv (deriv H) z)).re := by
  have ee : (fun w => fderiv ℝ (fun u => (H u).re) w d) =ᶠ[𝓝 z]
      (fun w => (d * deriv H w).re) := by
    filter_upwards [h.eventually_analyticAt] with w hw using analytic_real_dir hw d
  have ha : AnalyticAt ℂ (fun w => d * deriv H w) z := analyticAt_const.mul h.deriv
  rw [plane_second (analytic_real_C2 h), ee.fderiv_eq, analytic_real_dir ha,
    deriv_const_mul d h.deriv.differentiableAt]

theorem harmonic_real {H : ℂ → ℂ} {z : ℂ} (h : AnalyticAt ℂ H z) :
    planeLap (fun w => (H w).re) z = 0 := by
  rw [planeLap, analytic_real_second h, analytic_real_second h, one_mul, one_mul,
    ← mul_assoc I I, I_mul_I, neg_one_mul, neg_re, add_neg_cancel]

#print axioms plane_second
#print axioms analytic_real_dir
#print axioms analytic_real_C2
#print axioms analytic_real_second
#print axioms harmonic_real
end Helson
