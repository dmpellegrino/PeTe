import CircleMean
import Change

noncomputable section
namespace Helson
open MeasureTheory

theorem disk_mean {p : ℝ} (hp : 1 < p) (F : ℂ → ℂ)
    (dF : DifferentiableOn ℂ F (Metric.closedBall 0 1)) :
    (∫ x, F x ∂bergman p) = F 0 := by
  classical
  let D := Metric.closedBall (0:ℂ) 1
  let G := D.piecewise F (fun _ => 0)
  have mG : Measurable G :=
    dF.continuousOn.measurable_piecewise continuousOn_const Metric.isClosed_closedBall.measurableSet
  have eG (x : ℂ) (hx : x ∈ D) : G x = F x := Set.piecewise_eq_of_mem _ _ _ hx
  have dG : DifferentiableOn ℂ G D := dF.congr eG
  obtain ⟨M,hM⟩ := ((isCompact_closedBall (0:ℂ) 1).image_of_continuousOn dG.continuousOn.norm).bddAbove
  let c : ℂ := ((1+|M| : ℝ) : ℂ)⁻¹
  have hc : 0 < 1+|M| := by positivity
  have cn : c ≠ 0 := inv_ne_zero (Complex.ofReal_ne_zero.mpr hc.ne')
  have bG (x : ℂ) (hx : ‖x‖ ≤ 1) : ‖c*G x‖ ≤ 1 := by
    rw [norm_mul, show ‖c‖ = (1+|M|)⁻¹ by
      rw [show c = ((1+|M| : ℝ) : ℂ)⁻¹ by rfl, norm_inv, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hc], inv_mul_le_iff₀ hc, mul_one]
    have hx' : x ∈ D := by simpa [D] using hx
    exact (hM ⟨x,hx',rfl⟩).trans (by linarith [le_abs_self M])
  have h := bergman_mean hp (fun x => c*G x) (measurable_const.mul mG)
    ((differentiableOn_const _).mul dG) bG
  simp only [integral_const_mul, eG 0 (Metric.mem_closedBall_self zero_le_one)] at h
  refine Eq.trans ?_ (mul_left_cancel₀ cn h)
  apply integral_congr_ae
  filter_upwards [disk_ae p] with x hx
  exact (eG x (by simpa [D] using hx)).symm

theorem weighted_mean {p : ℝ} (hp : 1 < p) {z : ℂ} (hz : ‖z‖ < 1) (F : ℂ → ℂ)
    (dF : DifferentiableOn ℂ F (Metric.closedBall 0 1)) :
    (∫ x, (jac (-z) x ^ p : ℝ) • F x ∂bergman p) = F z := by
  have hd : DifferentiableOn ℂ (phi z) (Metric.closedBall 0 1) := by
    intro x hx
    rw [Metric.mem_closedBall, dist_zero_right] at hx
    exact (phi_deriv hz hx).differentiableAt.differentiableWithinAt
  have h := disk_mean hp (F ∘ phi z) (dF.comp hd (by
    intro x hx
    rw [Metric.mem_closedBall, dist_zero_right] at hx ⊢
    exact phi_disk hz hx))
  have hn : ‖-z‖ < 1 := by rwa [norm_neg]
  rw [phi_bergman hp hn, Function.comp_apply, show phi z 0 = z by simp [phi]] at h
  refine Eq.trans ?_ h
  apply integral_congr_ae
  filter_upwards [disk_ae p] with x hx
  have he := phi_left hn hx
  rw [neg_neg] at he
  simp only [Function.comp_apply, he]

#print axioms disk_mean
#print axioms weighted_mean
end Helson
