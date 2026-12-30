import CutRadii
import StabilityScale

noncomputable section
namespace Helson

theorem peak_growth {p : ℝ} (hp : 1 < p) (hu : p ≤ 2) {f : ℂ → ℝ} (hf : f 0 ≤ 1)
    (hmax : ∀ z : ℂ, ‖z‖ ≤ 1 → diskV p z * f z ≤ f 0)
    (z : ℂ) (hz : ‖z‖ ≤ 1/2) : f z - f 0 ≤ 8*‖z‖^2 := by
  have hz' : ‖z‖^2 ≤ 1/4 := by nlinarith [norm_nonneg z]
  obtain ⟨hl, hu'⟩ : 1-2*‖z‖^2 ≤ diskV p z ∧ diskV p z ≤ 1-‖z‖^2 :=
    threshold_bounds hp hu (by linarith)
  have hv : 1/2 ≤ diskV p z := by linarith
  have h1 : 0 ≤ 1-diskV p z := by linarith [sq_nonneg ‖z‖]
  apply le_of_mul_le_mul_left _ (show 0 < diskV p z by linarith)
  linarith only [hmax z (by linarith), mul_le_mul_of_nonneg_right hf h1,
    hl, mul_le_mul_of_nonneg_right hv (sq_nonneg ‖z‖), sq_nonneg ‖z‖]

#print axioms peak_growth
end Helson
