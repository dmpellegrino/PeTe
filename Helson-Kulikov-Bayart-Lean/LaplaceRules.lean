import LaplaceMin

noncomputable section
namespace Helson
open Filter Topology

variable {f g : ℂ → ℝ} {z : ℂ}

theorem planeLap_add (hf : ContDiffAt ℝ 2 f z) (hg : ContDiffAt ℝ 2 g z) :
    planeLap (fun x => f x + g x) z = planeLap f z + planeLap g z := by
  have hd : fderiv ℝ (fun x => f x + g x) =ᶠ[𝓝 z]
      (fun x => fderiv ℝ f x + fderiv ℝ g x) := by
    filter_upwards [hf.eventually (by simp), hg.eventually (by simp)] with x hx hy
    exact fderiv_add (hx.differentiableAt (by norm_num)) (hy.differentiableAt (by norm_num))
  have df := (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt le_rfl
  have dg := (hg.fderiv_right (m := 1) (by norm_num)).differentiableAt le_rfl
  unfold planeLap
  rw [hd.fderiv_eq, fderiv_add df dg]
  simp only [ContinuousLinearMap.add_apply]
  ring

theorem planeLap_sub (hf : ContDiffAt ℝ 2 f z) (hg : ContDiffAt ℝ 2 g z) :
    planeLap (fun x => f x - g x) z = planeLap f z - planeLap g z := by
  have hd : fderiv ℝ (fun x => f x - g x) =ᶠ[𝓝 z]
      (fun x => fderiv ℝ f x - fderiv ℝ g x) := by
    filter_upwards [hf.eventually (by simp), hg.eventually (by simp)] with x hx hy
    exact fderiv_sub (hx.differentiableAt (by norm_num)) (hy.differentiableAt (by norm_num))
  have df := (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt le_rfl
  have dg := (hg.fderiv_right (m := 1) (by norm_num)).differentiableAt le_rfl
  unfold planeLap
  rw [hd.fderiv_eq, fderiv_sub df dg]
  simp only [ContinuousLinearMap.sub_apply]
  ring

#print axioms planeLap_add
#print axioms planeLap_sub
end Helson
