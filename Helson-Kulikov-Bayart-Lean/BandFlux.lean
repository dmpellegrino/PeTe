import HarmonicReal
import DiskCapacity
import DiskFlux

noncomputable section
namespace Helson
open MeasureTheory Filter Topology
open scoped Real

/-- Local data for an arbitrary potential. The logarithm is used only in the open disk. -/
structure DiskPotential (p : ℝ) (u : ℂ → ℝ) : Prop where
  cont : Continuous u
  boundary : ∀ z, ‖z‖ = 1 → u z = 0
  pos : ∀ z, ‖z‖ < 1 → 0 < u z
  smooth : ∀ z, ‖z‖ < 1 → ContDiffAt ℝ 2 (fun w => Real.log (u w)) z
  lower : ∀ z, ‖z‖ < 1 → -(4*π*p)*tauWeight z ≤ planeLap (fun w => Real.log (u w)) z

def bandField (u : ℂ → ℝ) (γ : ℝ → ℝ) (v : ℂ) :=
  diskExt (fun z => γ (u z) * fderiv ℝ (fun w => Real.log (u w)) z v)

variable {u : ℂ → ℝ} {γ : ℝ → ℝ} {a b p r : ℝ}

theorem diskPotential_exp (h : DiskPotential p u) {z : ℂ} (hz : ‖z‖ < 1) :
    u =ᶠ[𝓝 z] (fun w => Real.exp (Real.log (u w))) := by
  filter_upwards [h.cont.continuousAt.eventually (lt_mem_nhds (h.pos z hz))] with w hw
  exact (Real.exp_log hw).symm

theorem ramp_regular (h : DiskPotential p u) (hc : ContDiff ℝ 1 γ)
    {z : ℂ} (hz : ‖z‖ < 1) : ContDiffAt ℝ 1 (fun w => γ (u w)) z := by
  have hu : ContDiffAt ℝ 2 u z :=
    (h.smooth z hz).exp.congr_of_eventuallyEq (diskPotential_exp h hz)
  exact hc.contDiffAt.comp z (hu.of_le (by norm_num))

theorem bandField_flux (h : DiskPotential p u) (ha : 0 < a) (hc : ContDiff ℝ 1 γ)
    (hl : ∀ x, x ≤ a → γ x = 0) (v : ℂ) :
    Integrable (fun z => fderiv ℝ (bandField u γ v) z v) diskArea ∧
    (∫ z, fderiv ℝ (bandField u γ v) z v ∂diskArea) = 0 := by
  have hd := diskExt_data (F := fun z => γ (u z) * fderiv ℝ (fun w => Real.log (u w)) z v)
    h.cont h.boundary ha (fun z hz => by simp only [hl _ hz, zero_mul]) (fun z hz =>
      (ramp_regular h hc hz).mul (((h.smooth z hz).fderiv_right (m := 1) (by norm_num)).clm_apply
        contDiffAt_const))
  exact disk_flux hd.1 hd.2 v

theorem bandField_dir (h : DiskPotential p u) (hc : ContDiff ℝ 1 γ)
    (hd : ∀ x, 0 ≤ deriv γ x ∧ deriv γ x ≤ 1) (hh : ∀ x, b ≤ x → γ x = r)
    (hb : 0 < b) {z : ℂ} (hz : ‖z‖ < 1) (v : ℂ) :
    (fderiv ℝ (diskExt (fun w => γ (u w))) z v)^2 ≤
      b * (fderiv ℝ (bandField u γ v) z v - γ (u z) *
        fderiv ℝ (fderiv ℝ (fun w => Real.log (u w))) z v v) := by
  let L := fun w => Real.log (u w)
  have hs : ContDiffAt ℝ 2 L z := h.smooth z hz
  have ht := (hs.differentiableAt (by norm_num)).hasFDerivAt.exp
  have du : HasFDerivAt u (u z • fderiv ℝ L z) z := by
    have he : Real.exp (L z) = u z := Real.exp_log (h.pos z hz)
    rw [he] at ht
    exact ht.congr_of_eventuallyEq (diskPotential_exp h hz)
  have dq := (hc.differentiable le_rfl (u z)).hasDerivAt.comp_hasFDerivAt z du
  have dv := ((hs.fderiv_right (m := 1) (by norm_num)).clm_apply
    (contDiffAt_const (c := v))).differentiableAt le_rfl
  have hw : 0 ≤ deriv γ (u z) * u z := mul_nonneg (hd _).1 (h.pos z hz).le
  have hm : deriv γ (u z) * u z ≤ b := by
    rcases le_or_gt (u z) b with he|he
    · exact (mul_le_of_le_one_left (h.pos z hz).le (hd _).2).trans he
    have e : γ =ᶠ[𝓝 (u z)] (fun _ => r) := by
      filter_upwards [lt_mem_nhds he] with x hx using hh _ (le_of_lt hx)
    rw [e.deriv_eq, deriv_const, zero_mul]
    exact hb.le
  unfold bandField
  rw [(diskExt_in _ hz).fderiv_eq, (diskExt_in _ hz).fderiv_eq, plane_second hs v]
  change (fderiv ℝ (γ ∘ u) z v)^2 ≤ b * (fderiv ℝ
    (fun w => (γ ∘ u) w * fderiv ℝ L w v) z v -
    (γ ∘ u) z * fderiv ℝ (fun w => fderiv ℝ L w v) z v)
  rw [(dq.mul dv.hasFDerivAt).fderiv, dq.fderiv]
  simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.add_apply, smul_eq_mul]
  nlinarith only [mul_le_mul_of_nonneg_right hm (mul_nonneg hw (sq_nonneg (fderiv ℝ L z v)))]

#print axioms diskPotential_exp
#print axioms ramp_regular
#print axioms bandField_flux
#print axioms bandField_dir
end Helson
