import LayerComparison
import LevelOrder
import CutInvariance

noncomputable section
namespace Helson
open MeasureTheory

variable {p : ℝ} {g : ℂ → ℝ}

/-- Distribution monotonicity implies the entropy cut inequality. -/
theorem disk_cuts_of_order (hp : 1 < p) (mg : Measurable g)
    (hg : ∀ z, 0 ≤ g z) (bg : ∃ M : ℝ, ∀ᵐ z ∂bergman p, g z ≤ M)
    (ng : ∫ z, g z ∂bergman p = 1) (hv : ∀ z, ‖z‖ < 1 → diskV p z * g z ≤ 1)
    (ho : LevelMonotone p (fun z => diskV p z * g z)) :
    DiskCuts p g := by
  intro t ht
  have h := layer_comparison hp (distribution_data hp mg hg bg ng hv)
    (reference_data hp) (layer_order hp ho) ht
  rw [show -(p/(p-1)) - (∫ z, ent (g z) (diskV p z) ∂bergman p) = diskDeficit p g by
    unfold diskDeficit deficit diskV; ring] at h
  exact h

theorem disk_nonneg_of_cuts (hp : 1 < p)
    (hv : ∀ z, ‖z‖ < 1 → diskV p z * g z ≤ 1) (hc : DiskCuts p g) :
    0 ≤ diskDeficit p g := by
  have he : ∀ᵐ z ∂diskArea, (cutG 1 (diskV p z) - cutG 1 (diskV p z * g z)) * tauWeight z = 0 := by
    rw [diskArea_open]
    filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with z hz
    rw [Metric.mem_ball, dist_zero_right] at hz
    have hv' : diskV p z ≤ 1 := Real.rpow_le_one (by nlinarith [norm_nonneg z])
      (sub_le_self _ (sq_nonneg _)) (by linarith)
    simp only [cutG, max_eq_right (sub_nonpos.mpr hv'), max_eq_right (sub_nonpos.mpr (hv z hz)),
      sub_self, zero_mul]
  have h := hc 1 ⟨zero_lt_one,le_rfl⟩
  rwa [integral_eq_zero_of_ae he, zero_mul] at h

#print axioms disk_cuts_of_order
#print axioms disk_nonneg_of_cuts
end Helson
