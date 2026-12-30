import CutRadii
import CubicCut

noncomputable section
namespace Helson
open MeasureTheory
open scoped Real

def cutSlope (p r : ℝ) (z : ℂ) :=
  max (diskV p z - threshold p r) 0 * diskV p z * tauWeight z

def cutDiff (p r : ℝ) (g : ℂ → ℝ) (z : ℂ) :=
  (cutG (threshold p r) (diskV p z) - cutG (threshold p r) (diskV p z * g z)) * tauWeight z

theorem tau_upper {r : ℝ} (hr : 0 < r) (hs : r ≤ 1/12) {z : ℂ} (hz : ‖z‖ ≤ 3*r) :
    tauWeight z ≤ 1 := by
  have h := tau_den hr hs hz
  have hp : 1/π ≤ (1:ℝ)/2 := by
    rw [div_le_div_iff₀ Real.pi_pos (by norm_num)]
    linarith [Real.pi_gt_three]
  exact div_le_one_of_le₀ (hp.trans h) (sq_nonneg _)

theorem slope_bdd {p r : ℝ} (hp : 1 < p) (hu : p ≤ 2) (hr : 0 < r) (hs : r ≤ 1/12) :
    ∃ C : ℝ, ∀ z : ℂ, ‖z‖ ≤ 1 → ‖cutSlope p r z‖ ≤ C := by
  refine ⟨1, fun z hz => ?_⟩
  rcases le_total ‖z‖ (3*r) with h|h
  · have ht : 0 ≤ threshold p r := Real.rpow_nonneg (by nlinarith) _
    have hv : diskV p z ≤ 1 := by
      exact ((threshold_bounds hp hu (show ‖z‖^2 ≤ 1 by nlinarith [norm_nonneg z])).2).trans
        (sub_le_self _ (sq_nonneg _))
    have hn : 0 ≤ diskV p z := Real.rpow_nonneg (by nlinarith [norm_nonneg z]) _
    have hw : 0 ≤ tauWeight z := by unfold tauWeight; positivity
    have hm : 0 ≤ max (diskV p z - threshold p r) 0 := le_max_right _ _
    unfold cutSlope
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (mul_nonneg hm hn) hw)]
    exact mul_le_one₀ (mul_le_one₀ (max_le (by linarith) zero_le_one) hn hv) hw (tau_upper hr hs h)
  · have ht : diskV p z - threshold p r ≤ 0 := by
      linarith [outer_gap hp hu hr hs h hz, sq_nonneg r]
    simp [cutSlope, max_eq_right ht]

theorem diff_integrable {p r : ℝ} (hp : 1 < p) (hu : p ≤ 2) (hr : 0 < r) (hs : r ≤ 1/12)
    (g : ℂ → ℝ) (mg : Measurable g) (hmax : ∀ z : ℂ, ‖z‖ ≤ 1 → diskV p z * g z ≤ 1)
    (hout : ∀ z : ℂ, 3*r ≤ ‖z‖ → ‖z‖ ≤ 1 → diskV p z * g z ≤ threshold p r) :
    Integrable (cutDiff p r g) diskArea := by
  letI : IsFiniteMeasure diskArea := isFiniteMeasure_restrict.mpr measure_closedBall_lt_top.ne
  have ht : 0 ≤ threshold p r := by
    nlinarith [(threshold_bounds hp hu (show r^2 ≤ 1 by nlinarith)).1]
  have hi : Integrable (fun z => cutG (threshold p r) (diskV p z * g z) * tauWeight z)
      diskArea := by
    apply (integrable_const (1 : ℝ)).mono'
    · apply Measurable.aestronglyMeasurable
      unfold cutG diskV tauWeight
      fun_prop
    unfold diskArea
    filter_upwards [ae_restrict_mem Metric.isClosed_closedBall.measurableSet] with z hz
    rw [Metric.mem_closedBall, dist_zero_right] at hz
    rcases le_total ‖z‖ (3*r) with h|h
    · have hm : max (diskV p z * g z - threshold p r) 0 ≤ 1 :=
        max_le ((sub_le_self _ ht).trans (hmax z hz)) zero_le_one
      have hc : cutG (threshold p r) (diskV p z * g z) ≤ 1 := by
        unfold cutG
        linarith [pow_le_pow_left₀ (le_max_right _ _) hm 2]
      have hw : 0 ≤ tauWeight z := by unfold tauWeight; positivity
      have hg : 0 ≤ cutG (threshold p r) (diskV p z * g z) := by unfold cutG; positivity
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hg hw)]
      exact mul_le_one₀ hc hw (tau_upper hr hs h)
    · simp [cutG, max_eq_right (sub_nonpos.mpr (hout z h hz))]
  apply ((cut_integrable hp ht).sub hi).congr
  filter_upwards with z
  simp only [Pi.sub_apply, cutDiff, sub_mul]

#print axioms tau_upper
#print axioms slope_bdd
#print axioms diff_integrable
end Helson
