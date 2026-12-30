import CheegerField
import SharpCircle

noncomputable section
namespace Helson
open MeasureTheory Set
open scoped Real

theorem compact_calibration {K : Set ℂ} (hk : IsCompact K) (hs : K ⊆ Metric.ball (0:ℂ) 1) :
    ∃ X Y : ℂ → ℝ, ContDiff ℝ 1 X ∧ ContDiff ℝ 1 Y ∧
      (∀ z : ℂ, ‖z‖ < 1 → X z ^ 2 + Y z ^ 2 ≤ tauWeight z) ∧
      ∀ z ∈ K, planeDiv X Y z = 2 * Real.sqrt π * tauWeight z := by
  have hm : ∃ a : ℝ, a < 1 ∧ ∀ z ∈ K, ‖z‖^2 ≤ a := by
    rcases K.eq_empty_or_nonempty with h|h
    · exact ⟨0,zero_lt_one,by simp [h]⟩
    obtain ⟨w,hw,he⟩ := hk.exists_isMaxOn h (continuous_norm.pow 2).continuousOn
    have hu := hs hw
    rw [Metric.mem_ball, dist_zero_right] at hu
    exact ⟨‖w‖^2,by nlinarith [norm_nonneg w],fun _ hz => he hz⟩
  obtain ⟨a,ha,h⟩ := hm
  obtain ⟨q,cq,hq,hd⟩ := cheeger_coefficient ha
  obtain ⟨cx,cy,hb⟩ := radial_admissible cq hq
  exact ⟨_,_,cx,cy,hb,fun z hz => hd z (h z hz)⟩

theorem disk_cheeger {g : ℂ → ℝ} (cg : ContDiff ℝ 1 g)
    (hs : tsupport g ⊆ Metric.ball (0:ℂ) 1) :
    2 * Real.sqrt π * (∫ z, g z * tauWeight z ∂diskArea) ≤
      ∫ z, Real.sqrt (planeEnergy g z) * Real.sqrt (tauWeight z) ∂diskArea := by
  obtain ⟨X,Y,cx,cy,hw,hd⟩ := compact_calibration (tau_on_support hs).2 hs
  rw [← integral_const_mul]
  refine le_trans (le_of_eq (integral_congr_ae ?_)) (flux_comparison cg hs cx cy hw)
  filter_upwards with z
  by_cases hz : z ∈ tsupport g
  · rw [hd z hz, mul_left_comm]
  · have he : g z = 0 := by
      by_contra hn
      exact hz (subset_tsupport g hn)
    simp [he]

theorem compact_flux_linear {K : Set ℂ} (hk : IsCompact K) (hs : K ⊆ Metric.ball (0:ℂ) 1) :
    ∃ X Y : ℂ → ℝ, ContDiff ℝ 1 X ∧ ContDiff ℝ 1 Y ∧
      (∀ z : ℂ, ‖z‖ < 1 → X z ^ 2 + Y z ^ 2 ≤ tauWeight z) ∧
      (∫ z, K.indicator (planeDiv X Y) z ∂diskArea) =
        2 * Real.sqrt π * ∫ z, K.indicator tauWeight z ∂diskArea := by
  obtain ⟨X,Y,cx,cy,hw,hd⟩ := compact_calibration hk hs
  refine ⟨X,Y,cx,cy,hw,?_⟩
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with z
  by_cases hz : z ∈ K
  · simp [hz,hd z hz]
  · simp [hz]

#print axioms compact_calibration
#print axioms disk_cheeger
#print axioms compact_flux_linear
end Helson
