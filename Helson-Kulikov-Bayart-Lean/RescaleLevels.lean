import ClosedLayers
import LevelLimit

noncomputable section
namespace Helson
open MeasureTheory

def ClosedLevelMonotone (p : ℝ) (u : ℂ → ℝ) : Prop :=
  ∀ x y : ℝ, 0 < x → x ≤ y → (∃ z, ‖z‖ < 1 ∧ y < u z) →
    y^(1/p) * (1+closedTail u y) ≤ x^(1/p) * (1+closedTail u x)

theorem undo_level_scale {p m : ℝ} (hm : 0 < m) {u : ℂ → ℝ}
    (ho : ClosedLevelMonotone p (fun z => u z / m)) :
    ClosedLevelMonotone p u := by
  have he (a : ℝ) : closedTail (fun z => u z/m) (a/m) = closedTail u a := by
    simp only [closedTail, div_le_div_iff_of_pos_right hm]
  intro x y hx hxy hy
  obtain ⟨z,hz,hyz⟩ := hy
  have h := ho (x/m) (y/m) (div_pos hx hm) (div_le_div_of_nonneg_right hxy hm.le)
    ⟨z,hz,(div_lt_div_iff_of_pos_right hm).mpr hyz⟩
  rw [he, he, Real.div_rpow (hx.le.trans hxy) hm.le,
    Real.div_rpow hx.le hm.le, div_mul_eq_mul_div, div_mul_eq_mul_div] at h
  exact (div_le_div_iff_of_pos_right (Real.rpow_pos_of_pos hm (1/p))).mp h

#print axioms undo_level_scale
end Helson
