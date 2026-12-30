import RotationSplit
import KernelRatio
import LocalProduct
import OscillationMean
noncomputable section
namespace Helson
open MeasureTheory Real Metric Set MvPolynomial
variable {n : ℕ} {p κ : ℝ}

theorem rawZ_cont (hk : 1 < κ) (P : MvPolynomial (Fin n) ℂ) (i : Fin n)
    {w : ℂ} (hw : ‖w‖ < 1) (y : Fin n → ℂ) :
    ContinuousOn (fun z => ‖rawZ p κ P i w y z‖^2) (closedBall 0 1) := by
  have hc : ContinuousOn (rawKernel p κ w) (closedBall 0 1) := by
    intro z hz
    exact (kernel_smooth p κ hw (show ‖z‖ ≤ 1 by simpa using hz)).continuousAt.continuousWithinAt
  have he : Continuous (fun z => eval (Function.update y i z) P) :=
    P.continuous_eval.comp (continuous_const.update i continuous_id)
  exact ((((mazur_continuous hk).comp he).continuousOn.sub
    (hc.mul continuousOn_const)).norm.pow 2)

theorem local_residual (hp : 1 < p) (hk : p ≤ κ) (hu : κ ≤ 2)
    (P : MvPolynomial (Fin n) ℂ) (i : Fin n) {w : ℂ} (hw : ‖w‖ < 1)
    (y : Fin n → ℂ) {z : ℂ} {X : ℝ} (hz : ‖z‖ < 1) (hx : radialDepth z ≤ X)
    (θ : ℝ) (ht : exp X*‖(1:ℂ)-Complex.exp (θ*Complex.I)‖ < 1/32) :
    let r := exp (-X)/8
    let Z := rawZ p κ P i w y
    ‖Z z - Z (turn θ z)‖^2 ≤
      3584000000000000*fracGap κ (exp X) θ * (1/r^2 * ∫ u in ball z (2*r), ‖Z u‖^2) := by
  intro r Z
  let f := fun u => analyticSlice p κ P i w (phi (-w) u) y
  let b := analyticSlice p κ P i w 0 y
  let B := rawKernel p κ w
  let V := fun u => mazur κ (f u) - mazur κ b
  have hr : 0 < r := by unfold r; positivity
  have hsub := double_interior hr (interior_radius hz hx)
  have hw' : ‖-w‖ < 1 := by rwa [norm_neg]
  have he (u : ℂ) (h : ‖u‖ ≤ 1) : Z u = B u * V u := by
    have ht' := phi_left hw' h
    rw [neg_neg] at ht'
    have hi := kernel_inverse p κ hw (phi_disk hw' h)
    rw [ht'] at hi
    unfold Z rawZ V f B b analyticSlice
    rw [mul_sub,ht',mazur_product κ (sliceFactor p κ w (phi (-w) u)),← mul_assoc,hi,one_mul]
  have hd : DifferentiableOn ℂ f (closedBall z (2*r)) := by
    have hd' : DifferentiableOn ℂ (phi (-w)) (closedBall z (2*r)) := by
      intro u h
      exact (phi_deriv hw' (show ‖u‖ ≤ 1 by simpa using ball_subset_closedBall (hsub h))).differentiableAt.differentiableWithinAt
    apply (analyticSlice_diff hp (hp.trans_le hk) P i hw y).comp hd'
    intro u h
    rw [mem_closedBall,dist_zero_right]
    exact phi_disk hw' (by simpa using ball_subset_closedBall (hsub h))
  have hv : ContinuousOn (fun u => ‖V u‖^2) (closedBall z (2*r)) :=
    ((((mazur_continuous (hp.trans_le hk)).comp_continuousOn hd.continuousOn).sub
      continuousOn_const).norm.pow 2)
  have iv : IntegrableOn (fun u => ‖V u‖^2) (ball z (2*r)) := (hv.integrableOn_compact (isCompact_closedBall _ _)).mono_set ball_subset_closedBall
  have iz : IntegrableOn (fun u => ‖Z u‖^2) (ball z (2*r)) :=
    ((rawZ_cont (p := p) (hp.trans_le hk) P i hw y).integrableOn_compact
      (isCompact_closedBall _ _)).mono_set (ball_subset_closedBall.trans
        (hsub.trans ball_subset_closedBall))
  have hI : ‖B z‖^2*(∫ u in ball z (2*r), ‖V u‖^2) ≤
      16*(∫ u in ball z (2*r), ‖Z u‖^2) := by
    rw [← integral_const_mul,← integral_const_mul]
    apply setIntegral_mono_on (iv.const_mul _) (iz.const_mul _) measurableSet_ball
    intro u h
    rw [he u (by simpa using ball_subset_closedBall (hsub (ball_subset_closedBall h))),
      norm_mul,mul_pow,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (kernel_ratio hp hk hu hw hr (interior_radius hz hx) h)
      (sq_nonneg _)
  let A := 1600000000/r^2 * ∫ u in ball z (2*r), ‖V u‖^2
  have hA : 0 ≤ A := mul_nonneg (by positivity) (integral_nonneg fun _ => sq_nonneg _)
  have hB (u) (h : u ∈ ball z r) : ‖mazur κ (f u) - mazur κ b‖ ≤ √A :=
    (Real.le_sqrt (norm_nonneg _) hA).mpr (oscillation_mean (hp.trans_le hk) hu hr hd h b)
  have hb := local_product b (hp.trans_le hk) hu
    (hd.mono (ball_subset_closedBall.trans (closedBall_subset_closedBall (show r ≤ 2*r by linarith))))
    hB hz θ ht (local_motion hp hk hu hw hz hx θ)
  rw [he z hz.le,he _ (by rw [turn_norm]; exact hz.le)]
  refine hb.trans ?_
  rw [Real.sq_sqrt hA]
  have hg : 0 ≤ fracGap κ (exp X) θ := by unfold fracGap; positivity
  have hM := mul_le_mul_of_nonneg_left hI (show 0 ≤ 140000*fracGap κ (exp X) θ*(1600000000/r^2) by positivity)
  unfold A
  unfold B at hM
  convert hM using 1 <;> ring

#print axioms local_residual
end Helson
