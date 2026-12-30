import MazurRemainder
noncomputable section
namespace Helson
open MeasureTheory Real
variable {p κ : ℝ}

theorem slice_remainder (hp : 1 < p) (hk : 1 < κ) (hu : κ ≤ 2) {f : ℂ → ℂ}
    (df : DifferentiableOn ℂ f (Metric.closedBall 0 1)) :
    (κ-1)*(∫ z, ‖mazur κ (f z) - mazur κ (f 0)‖^2 ∂bergman p) ≤
      2*((∫ z, ‖f z‖^κ ∂bergman p) - ‖f 0‖^κ) := by
  letI := bergman_probability hp
  let A := fun z => powerDual κ (f 0) * (f z - f 0)
  have da : DifferentiableOn ℂ A (Metric.closedBall 0 1) :=
    (differentiableOn_const _).mul (df.sub (differentiableOn_const _))
  have ha : (∫ z, (A z).re ∂bergman p) = 0 := by
    rw [disk_real_mean hp da]
    simp [A]
  have ia : Integrable (fun z => (A z).re) (bergman p) := (disk_cont_integrable hp da.continuousOn).re
  have hf : Integrable (fun z => ‖f z‖^κ) (bergman p) :=
    disk_cont_integrable hp (df.continuousOn.norm.rpow_const
      (fun _ _ => Or.inr (by linarith)))
  have hm : Integrable (fun z => ‖mazur κ (f z) - mazur κ (f 0)‖^2) (bergman p) :=
    disk_cont_integrable hp ((((mazur_continuous hk).comp_continuousOn
      df.continuousOn).sub continuousOn_const).norm.pow 2)
  have idiff : Integrable (fun z => ‖f z‖^κ - ‖f 0‖^κ) (bergman p) := hf.sub (integrable_const _) 
  have h := integral_mono (hm.const_mul (κ-1))
    (((hf.sub (integrable_const (‖f 0‖^κ))).sub (ia.const_mul κ)).const_mul 2)
    (fun z => mazur_remainder hk hu (f z) (f 0))
  simp only [Pi.sub_apply] at h
  rw [integral_const_mul,integral_const_mul,integral_sub idiff
    (ia.const_mul κ),integral_const_mul,ha,integral_sub hf (integrable_const _)] at h
  simpa using h

#print axioms slice_remainder
end Helson
