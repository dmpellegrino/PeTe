import CayleyMap
noncomputable section
namespace Helson
open MeasureTheory Set Filter Topology
open scoped Real

def cayPull (g : ℂ → ℝ) (z : ℂ) := if 1+z = 0 then 0 else g (cay z)

theorem cay_regular {g : ℂ → ℝ} (cg : ContDiff ℝ 1 g)
    (hs : tsupport g ⊆ Metric.ball (0:ℂ) 1) : ContDiff ℝ 1 (cayPull g) := by
  rw [contDiff_iff_contDiffAt]
  intro z
  by_cases hn : 1+z = 0
  · have he : z = -1 := by linear_combination hn
    subst z
    apply (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq
    filter_upwards [Complex.continuous_re.continuousAt.eventually
      (gt_mem_nhds (show (-1:ℂ).re < 0 by simp))] with w hw
    change w.re < 0 at hw
    unfold cayPull
    split
    · rfl
    rename_i h
    by_contra hne
    have hpos := cay_pos (show ‖cay w‖ < 1 by simpa using hs (subset_tsupport g hne))
    rw [cay_inv h] at hpos
    exact (not_lt.mpr hw.le) hpos
  have hd : ContDiffAt ℂ 1 cay z :=
    (contDiffAt_const.sub contDiffAt_id).div (contDiffAt_const.add contDiffAt_id) hn
  apply (cg.contDiffAt.comp z (hd.restrict_scalars ℝ)).congr_of_eventuallyEq
  filter_upwards [(continuous_const.add continuous_id).continuousAt.eventually
    (isOpen_ne.mem_nhds hn)] with w hw
  exact if_neg hw

theorem cay_pull_deriv {g : ℂ → ℝ} (cg : ContDiff ℝ 1 g) {z : ℂ} (h : 0 < z.re)
    (w : ℂ) : fderiv ℝ (cayPull g) z w = fderiv ℝ g (cay z) (w*cayD z) := by
  have he : cayPull g =ᶠ[𝓝 z] g ∘ cay := by
    filter_upwards [Complex.continuous_re.continuousAt.eventually (lt_mem_nhds h)] with v hv
    exact if_neg (cay_ne hv)
  rw [he.fderiv_eq, fderiv_comp z (cg.differentiable le_rfl _)
    ((cay_deriv h).differentiableAt.restrictScalars ℝ),
    ((cay_deriv h).hasFDerivAt.restrictScalars ℝ).fderiv]
  rfl

theorem cay_energy {g : ℂ → ℝ} (cg : ContDiff ℝ 1 g) {z : ℂ} (h : 0 < z.re) :
    planeEnergy (cayPull g) z = ‖cayD z‖^2 * planeEnergy g (cay z) := by
  have lin (L : ℂ →L[ℝ] ℝ) (v : ℂ) : L v = v.re * L 1 + v.im * L Complex.I := by
    have e : v = v.re • (1:ℂ) + v.im • Complex.I := by
      simp [Complex.real_smul]
    exact (congrArg L e).trans (by rw [map_add,map_smul,map_smul]; rfl)
  unfold planeEnergy
  rw [cay_pull_deriv cg h,cay_pull_deriv cg h,one_mul,lin _ (cayD z),
    lin _ (Complex.I*cayD z),Complex.sq_norm,Complex.normSq_apply]
  simp only [Complex.mul_re,Complex.mul_im,Complex.I_re,Complex.I_im]
  ring

#print axioms cay_regular
#print axioms cay_energy
end Helson
