import ThreeCosts
noncomputable section
namespace Helson
open MeasureTheory Real
variable {p : ℝ}

theorem depth_integrable (hp : 1 < p) : Integrable radialDepth (bergman p) := by
  apply ((disk_log_integrable hp).div_const (-p)).congr
  filter_upwards [disk_interior hp] with z hz
  rw [depth_formula hz,diskV,Real.log_rpow (show 0 < 1-‖z‖^2 by nlinarith [norm_nonneg z])]
  field_simp [show p ≠ 0 by linarith]
  ring

def shiftedDepth (w z : ℂ) := radialDepth (phi (-w) z) + log 4

theorem shifted_meas (w : ℂ) : Measurable (shiftedDepth w) := by
  unfold shiftedDepth radialDepth phi
  fun_prop

theorem shifted_pos (w z : ℂ) : 0 ≤ shiftedDepth w z :=
  add_nonneg (le_max_left _ _) (log_nonneg (by norm_num))

theorem shifted_integrable (hp : 1 < p) {w : ℂ} (hw : ‖w‖ < 1) :
    Integrable (shiftedDepth w) (bergman p) := by
  letI := bergman_probability hp
  apply ((depth_integrable hp).add (integrable_const
    (2*log 4 + log ((1-‖-w‖^2)⁻¹)))).mono' (shifted_meas w).aestronglyMeasurable
  filter_upwards [disk_interior hp] with z hz
  rw [Real.norm_of_nonneg (shifted_pos w z)]
  have h := (le_max_left _ _).trans (recentered_depth (show ‖-w‖ < 1 by simpa) hz)
  unfold shiftedDepth
  simp only [Pi.add_apply]
  linarith

namespace ClockData
variable {n : ℕ} (a : ClockData n p)

theorem bad_integrable (hp : 1 < p) (i : Fin (n+1)) (hw : ‖a.w i‖ < 1)
    {M : ℝ} (hm : ∀ᵐ z ∂bergman p, ‖a.B i z‖ ≤ M) :
    Integrable (a.badCost i) (bergman p) := by
  have mw : Measurable (a.badWeight i) :=
    Measurable.ite (a.exc_meas i) ((Lp.stronglyMeasurable (a.B i)).measurable.norm.pow_const 2)
      measurable_const
  apply ((shifted_integrable hp hw).mul_const (M^2)).mono'
    ((shifted_meas _).mul mw).aestronglyMeasurable
  filter_upwards [hm] with z hz
  change ‖shiftedDepth (a.w i) z * a.badWeight i z‖ ≤ _
  rw [Real.norm_of_nonneg (mul_nonneg (shifted_pos _ _) (show 0 ≤ a.badWeight i z by
    unfold badWeight; split <;> positivity))]
  apply mul_le_mul_of_nonneg_left _ (shifted_pos _ _)
  unfold badWeight
  split
  · exact pow_le_pow_left₀ (norm_nonneg _) hz _
  · exact sq_nonneg _

#print axioms bad_integrable
end ClockData
end Helson
