import CutTaylor
import CutSupport
import GapIntegration

noncomputable section
namespace Helson
open scoped Real

theorem cut_point {p r δ : ℝ} (hp : 1 < p) (hu : p ≤ 2) (hr : 0 < r) (hs : r ≤ 1/12)
    (hd : 0 ≤ δ) (g : ℂ → ℝ) (H : ℂ → ℂ)
    (hout : ∀ z : ℂ, 3*r ≤ ‖z‖ → ‖z‖ ≤ 1 → diskV p z * g z ≤ threshold p r)
    (hin : ∀ z : ℂ, ‖z‖ ≤ 3*r → g z ≤ 1-δ/2+(H z).re ∧
      (diskV p z*g z-diskV p z)^2 ≤ δ*r^2/1024) (z : ℂ) (hz : ‖z‖ ≤ 1) :
    diskPatch (r/2) (δ*r^2/8*(1/π)) z ≤ cutDiff p r g z + cutSlope p r z * (H z).re +
      diskPatch (3*r) (δ*r^2/1024*(1/π)) z := by
  have patch (a c : ℝ) : diskPatch a c z = if ‖z‖ ≤ a then c else 0 := by
    simp [diskPatch, Set.indicator, Metric.mem_closedBall]
  rw [patch, patch]
  by_cases hb : ‖z‖ ≤ 3*r
  · rw [if_pos hb]
    have hv : 0 ≤ diskV p z := Real.rpow_nonneg (by nlinarith [norm_nonneg z]) _
    have hw : 0 ≤ tauWeight z := by unfold tauWeight; positivity
    have hb' := tau_den hr hs hb
    have hd' : 0 < (1-‖z‖^2)^2 := by linarith only [hb']
    have hw' : tauWeight z ≤ 2*(1/π) := by
      unfold tauWeight
      rw [div_le_iff₀ hd']
      linarith only [mul_le_mul_of_nonneg_left hb' (by positivity : 0 ≤ 1/π)]
    have hm := cut_local (t := threshold p r) hv hd hw hw' (hin z hb).1 (hin z hb).2
    refine le_trans ?_ hm
    split_ifs with hi
    · have lw : 1/π ≤ tauWeight z := by
        unfold tauWeight
        rw [le_div_iff₀ hd']
        have ha : 0 ≤ 1-‖z‖^2 := by nlinarith [norm_nonneg z]
        exact mul_le_of_le_one_right (by positivity)
          (by simpa using pow_le_pow_left₀ ha (sub_le_self 1 (sq_nonneg ‖z‖)) 2)
      have hL := inner_slope hp hu hr hs hi
      have hB := mul_le_mul hL lw (by positivity) ((by positivity : 0 ≤ r^2/4).trans hL)
      linarith only [mul_le_mul_of_nonneg_left hB hd]
    · exact mul_nonneg (by positivity) (mul_nonneg (mul_nonneg (le_max_right _ _) hv) hw)
  · have ho := (not_le.mp hb).le
    have hi : ¬ ‖z‖ ≤ r/2 := by linarith
    have hv : diskV p z - threshold p r ≤ 0 := by
      linarith only [outer_gap hp hu hr hs ho hz, sq_nonneg r]
    simp [hb, hi, cutDiff, cutSlope, cutG, max_eq_right hv,
      max_eq_right (sub_nonpos.mpr (hout z ho hz))]

#print axioms cut_point
end Helson
