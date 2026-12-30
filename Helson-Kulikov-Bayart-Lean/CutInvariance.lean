import StabilityScale
import RealMean

noncomputable section
namespace Helson
open MeasureTheory

theorem bounded_cut_integrable {p t : ℝ} (hp : 1 < p) (ht : 0 ≤ t)
    {g : ℂ → ℝ} (mg : Measurable g) (bg : ∃ M : ℝ, ∀ z : ℂ, ‖z‖ ≤ 1 → g z ≤ M) :
    Integrable (fun z => cutG t (diskV p z * g z) * tauWeight z) diskArea := by
  obtain ⟨M,hM⟩ := bg
  have h := cut_integrable hp (show (0:ℝ) ≤ 0 by rfl)
  apply (h.const_mul (max M 1 ^ 2)).mono'
  · apply Measurable.aestronglyMeasurable
    unfold cutG tauWeight diskV
    fun_prop
  unfold diskArea
  filter_upwards [ae_restrict_mem Metric.isClosed_closedBall.measurableSet] with z hz
  rw [Metric.mem_closedBall, dist_zero_right] at hz
  have hv : 0 ≤ diskV p z := Real.rpow_nonneg (by nlinarith [norm_nonneg z]) _
  have hm : 0 ≤ max M 1 := zero_le_one.trans (le_max_right _ _)
  have hcut : max (diskV p z * g z - t) 0 ≤ max M 1 * diskV p z := by
    apply max_le _ (mul_nonneg hm hv)
    rw [mul_comm (max M 1)]
    exact (sub_le_self _ ht).trans (mul_le_mul_of_nonneg_left
      ((hM z hz).trans (le_max_left _ _)) hv)
  have hw : 0 ≤ tauWeight z := by unfold tauWeight; positivity
  have hc : 0 ≤ cutG t (diskV p z * g z) := by unfold cutG; positivity
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hc hw), ← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ hw
  unfold cutG
  rw [sub_zero, max_eq_left hv, ← mul_div_assoc, ← mul_pow]
  exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (le_max_right _ _) hcut 2) (by norm_num)

theorem recentered_cut_integral (p t : ℝ) (g : ℂ → ℝ) {w : ℂ} (hw : ‖w‖ < 1) :
    (∫ z, cutG t (diskV p z * g z) * tauWeight z ∂diskArea) =
    ∫ z, cutG t (diskV p z * recentered p g w z) * tauWeight z ∂diskArea := by
  rw [phi_area hw]
  apply integral_congr_ae
  unfold diskArea
  filter_upwards [ae_restrict_mem Metric.isClosed_closedBall.measurableSet] with z hz
  rw [Metric.mem_closedBall, dist_zero_right] at hz
  have hj := jac_pos hw hz
  have hτ : jac w z ^ 2 * tauWeight (phi w z) = tauWeight z := by
    unfold tauWeight
    rw [phi_balance hw hz, mul_pow, ← div_div, ← mul_div_assoc, mul_div_cancel₀ _ (pow_ne_zero 2 hj.ne')]
  dsimp only [smul_eq_mul, diskV]
  rw [recentered_weight p g hw hz, mul_left_comm, hτ]

theorem recentered_cuts {p : ℝ} (hp : 1 < p) {g : ℂ → ℝ} (mg : Measurable g)
    (bg : ∃ M : ℝ, ∀ z : ℂ, ‖z‖ ≤ 1 → g z ≤ M) {w : ℂ} (hw : ‖w‖ < 1)
    (hc : DiskCuts p g) : DiskCuts p (recentered p g w) := by
  have cb : ∃ M : ℝ, ∀ z : ℂ, ‖z‖ ≤ 1 → recentered p g w z ≤ M := by
    obtain ⟨M,hM⟩ := bg
    have hj := jac_continuous hp (show ‖-w‖ < 1 by rwa [norm_neg])
    rw [neg_neg] at hj
    obtain ⟨L,hL⟩ := ((isCompact_closedBall (0:ℂ) 1).image_of_continuousOn hj).bddAbove
    refine ⟨L * max M 1, fun z hz => ?_⟩
    have h1 : jac w z ^ p ≤ L :=
      hL ⟨z, by rwa [Metric.mem_closedBall, dist_zero_right], rfl⟩
    exact (mul_le_mul_of_nonneg_left ((hM _ (phi_disk hw hz)).trans (le_max_left _ 1))
      (Real.rpow_nonneg (jac_pos hw hz).le p)).trans
      (mul_le_mul_of_nonneg_right h1 (zero_le_one.trans (le_max_right _ _)))
  intro t ht
  have h := hc t ht
  simp only [sub_mul] at h ⊢
  rw [integral_sub (cut_integrable hp ht.1.le) (bounded_cut_integrable hp ht.1.le mg bg),
    recentered_cut_integral p t g hw] at h
  rw [integral_sub (cut_integrable hp ht.1.le) (bounded_cut_integrable hp ht.1.le
    (recentered_meas p mg w) cb), recentered_deficit hp g hw]
  exact h

theorem original_cut {p : ℝ} (hp : 1 < p) {g : ℂ → ℝ} (cg : Continuous g)
    {w : ℂ} (hw : ‖w‖ < 1) (hc : DiskCuts p g) : DiskCuts p (recentered p g w) := by
  obtain ⟨M,hM⟩ := ((isCompact_closedBall (0:ℂ) 1).image cg).bddAbove
  exact recentered_cuts hp cg.measurable
    ⟨M, fun z hz => hM ⟨z, by rwa [Metric.mem_closedBall, dist_zero_right], rfl⟩⟩ hw hc

#print axioms bounded_cut_integrable
#print axioms recentered_cut_integral
#print axioms recentered_cuts
#print axioms original_cut
end Helson
