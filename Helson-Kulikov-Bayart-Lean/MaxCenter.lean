import Means

noncomputable section
namespace Helson
open MeasureTheory

/-- The maximum of the weighted density is attained strictly inside the disk. -/
theorem exists_center {p : ℝ} (hp : 1 < p) (g : ℂ → ℝ)
    (cg : ContinuousOn g (Metric.closedBall 0 1)) (ng : ∫ z, g z ∂bergman p = 1) :
    ∃ w : ℂ, ‖w‖ < 1 ∧ ∀ z : ℂ, ‖z‖ ≤ 1 → (1-‖z‖^2)^p * g z ≤ (1-‖w‖^2)^p * g w := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have cb : Continuous (fun z : ℂ => (1-‖z‖^2)^p) :=
    (show Continuous (fun z : ℂ => 1-‖z‖^2) by fun_prop).rpow_const
      (fun _ => Or.inr hp0.le)
  obtain ⟨w, hw, hmax⟩ := (isCompact_closedBall (0:ℂ) 1).exists_isMaxOn
    ⟨0, Metric.mem_closedBall_self zero_le_one⟩ (cb.continuousOn.mul cg)
  have hm (z : ℂ) (hz : ‖z‖ ≤ 1) : (1-‖z‖^2)^p * g z ≤ (1-‖w‖^2)^p * g w :=
    hmax (show z ∈ Metric.closedBall (0:ℂ) 1 by rwa [Metric.mem_closedBall, dist_zero_right])
  refine ⟨w, ?_, hm⟩
  rw [Metric.mem_closedBall, dist_zero_right] at hw
  apply hw.lt_of_ne
  intro he
  have hd : ∀ᵐ z ∂bergman p, ‖z‖ < 1 := by
    unfold bergman
    apply Filter.Eventually.filter_mono (withDensity_absolutelyContinuous _ _).ae_le
    rw [diskArea_open]
    filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with z hz
    rwa [Metric.mem_ball, dist_zero_right] at hz
  have hg : g ≤ᵐ[bergman p] 0 := by
    filter_upwards [hd] with z hz
    have h := hm z hz.le
    rw [he, one_pow, sub_self, Real.zero_rpow hp0.ne', zero_mul] at h
    exact nonpos_of_mul_nonpos_right h
      (Real.rpow_pos_of_pos (by nlinarith [norm_nonneg z]) p)
  have hi := integral_nonpos_of_ae hg
  rw [ng] at hi
  exact not_le.mpr zero_lt_one hi

#print axioms exists_center
end Helson
