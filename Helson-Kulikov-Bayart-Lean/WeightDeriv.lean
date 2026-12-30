import LaplaceMin
noncomputable section
namespace Helson
open Complex Filter Topology

def diskBase (z : ℂ) : ℝ := 1 - ‖z‖^2

theorem diskBase_pos {z : ℂ} (hz : ‖z‖ < 1) : 0 < diskBase z := by
  unfold diskBase
  nlinarith [norm_nonneg z]

theorem diskBase_C2 : ContDiff ℝ 2 diskBase := by
  exact contDiff_const.sub (contDiff_norm_sq ℝ (E := ℂ))

theorem diskBase_dir (z d : ℂ) :
    fderiv ℝ diskBase z d = -2 * (z.re*d.re + z.im*d.im) := by
  have he : diskBase = fun w => 1 - (reCLM w * reCLM w + imCLM w * imCLM w) := by
    ext w
    simp only [diskBase, Complex.sq_norm, normSq_apply, reCLM_apply, imCLM_apply]
  have dr := reCLM.hasFDerivAt (x := z)
  have di := imCLM.hasFDerivAt (x := z)
  rw [he, (((dr.mul dr).add (di.mul di)).const_sub 1).fderiv]
  simp
  ring

theorem disk_log_dir (p : ℝ) {z : ℂ} (hz : 0 < diskBase z) (d : ℂ) :
    fderiv ℝ (fun w => p * Real.log (diskBase w)) z d =
      (-2*p) * ((z.re*d.re + z.im*d.im) * (diskBase z)⁻¹) := by
  have hb := (diskBase_C2.differentiable (by norm_num) z).hasFDerivAt
  rw [((hb.log hz.ne').const_mul p).fderiv]
  simp only [ContinuousLinearMap.smul_apply, smul_eq_mul, diskBase_dir]
  ring

theorem disk_log_second_dir (p : ℝ) {z : ℂ} (hz : 0 < diskBase z) (d : ℂ) :
    fderiv ℝ (fun w => fderiv ℝ (fun u => p * Real.log (diskBase u)) w d) z d =
      -2*p*((d.re*d.re+d.im*d.im) / diskBase z +
        2*(z.re*d.re+z.im*d.im)^2 / (diskBase z)^2) := by
  have he : (fun w => fderiv ℝ (fun u => p * Real.log (diskBase u)) w d) =ᶠ[𝓝 z]
      (fun w => (-2*p) * ((w.re*d.re + w.im*d.im) * (diskBase w)⁻¹)) := by
    filter_upwards [diskBase_C2.continuous.continuousAt.eventually (lt_mem_nhds hz)]
      with w hw using disk_log_dir p hw d
  have hb := (diskBase_C2.differentiable (by norm_num) z).hasFDerivAt
  have hi := (hasDerivAt_inv hz.ne').comp_hasFDerivAt z hb
  have hl := (reCLM.hasFDerivAt (x := z) |>.mul_const d.re).add
    (imCLM.hasFDerivAt.mul_const d.im)
  rw [he.fderiv_eq]
  change fderiv ℝ (fun w => -2*p*((reCLM w*d.re+imCLM w*d.im)*((fun y : ℝ => y⁻¹) ∘ diskBase) w)) z d = _
  rw [((hl.mul hi).const_mul (-2*p)).fderiv]
  simp only [Function.comp_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.add_apply,
    smul_eq_mul, reCLM_apply, imCLM_apply, diskBase_dir]
  ring

#print axioms diskBase_pos
#print axioms diskBase_C2
#print axioms diskBase_dir
#print axioms disk_log_dir
#print axioms disk_log_second_dir
end Helson
