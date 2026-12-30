import FluxGeometry

noncomputable section
namespace Helson
open MeasureTheory Set Complex
open scoped Real

def sqDisk (a : ℝ) := {z : ℂ | ‖z‖^2 ≤ a}
def fieldX (q : ℝ → ℝ) (z : ℂ) := z.re * q (‖z‖^2)
def fieldY (q : ℝ → ℝ) (z : ℂ) := z.im * q (‖z‖^2)

theorem radial_div {q : ℝ → ℝ} {z : ℂ} (hq : DifferentiableAt ℝ q (‖z‖^2)) :
    planeDiv (fieldX q) (fieldY q) z =
      2 * deriv (fun x => x*q x) (‖z‖^2) := by
  let s := fun w : ℂ => ‖w‖^2
  have ds := ((contDiff_norm_sq ℝ (E := ℂ) (n := 1)).differentiable le_rfl z).hasFDerivAt
  have he (v : ℂ) : fderiv ℝ s z v = 2*(z.re*v.re+z.im*v.im) := by
    have h := diskBase_dir z v
    unfold diskBase at h
    rw [(ds.const_sub 1).fderiv, ContinuousLinearMap.neg_apply] at h
    change -fderiv ℝ s z v = _ at h
    linarith
  have dq := hq.hasDerivAt.comp_hasFDerivAt z ds
  change fderiv ℝ (fun w => reCLM w * (q ∘ s) w) z 1 +
    fderiv ℝ (fun w => imCLM w * (q ∘ s) w) z I = _
  have d : HasFDerivAt (q ∘ s) (deriv q (‖z‖^2) • fderiv ℝ s z) z := dq
  rw [(reCLM.hasFDerivAt.mul d).fderiv, (imCLM.hasFDerivAt.mul d).fderiv,
    ((hasDerivAt_id' _).mul hq.hasDerivAt).deriv]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul,
    he, reCLM_apply, imCLM_apply, one_re, one_im, I_re, I_im, Function.comp_apply]
  simp only [s, Complex.sq_norm, normSq_apply]
  ring

theorem radial_area {a : ℝ} (ha : 0 ≤ a) (hu : a ≤ 1) {F : ℂ → ℝ}
    {f : ℝ → ℝ} (mf : Measurable f) (he : ∀ z, ‖z‖^2 ≤ a → F z = f (‖z‖^2)) :
    (∫ z, (sqDisk a).indicator F z ∂diskArea) = π * ∫ x in (0:ℝ)..a, f x := by
  have m := mf.indicator (measurableSet_Iic (a := a))
  have e : (sqDisk a).indicator F = fun z : ℂ => (Iic a).indicator f (‖z‖^2) := by
    funext z
    by_cases h : ‖z‖^2 ≤ a
    · simp [indicator, sqDisk, h, he z h]
    · simp [indicator, sqDisk, h]
  have hi : Icc (0:ℝ) 1 ∩ Iic a = Icc 0 a := by
    ext x
    exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,h.2.trans hu⟩,h.2⟩⟩
  rw [e, ← integral_map (by fun_prop : AEMeasurable (fun z : ℂ => ‖z‖^2) diskArea)
    m.aestronglyMeasurable, disk_radius, integral_smul_measure, smul_eq_mul,
    ENNReal.toReal_ofReal Real.pi_pos.le, setIntegral_indicator measurableSet_Iic, hi,
    integral_Icc_eq_integral_Ioc, intervalIntegral.integral_of_le ha]

#print axioms radial_div
#print axioms radial_area
end Helson
