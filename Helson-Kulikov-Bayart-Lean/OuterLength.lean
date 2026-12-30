import IntegratedBudget
noncomputable section
namespace Helson
open MeasureTheory Real
open scoped ComplexConjugate
variable {n : ℕ} {p : ℝ}

theorem clock_duration {x k H t : ℝ} (hx : 0 ≤ x) (hk : 0 ≤ k)
    (ht : clock H k ≤ t) : max (clock H x-t) 0 ≤ 5 * max (x-k) 0 := by
  apply max_le _ (by positivity)
  rcases le_total x k with h|h
  · exact (sub_nonpos.mpr ((clock_mono H hx h).trans ht)).trans (by positivity)
  have hi : 0 < 1+k := by linarith
  have hj : 0 < 1+x := by linarith
  have hl := log_le_sub_one_of_pos (div_pos hj hi)
  rw [log_div hj.ne' hi.ne'] at hl
  have hr : (1+x)/(1+k) ≤ x-k+1 := (div_le_iff₀ hi).mpr
    (by nlinarith [mul_nonneg hk (sub_nonneg.mpr h)])
  rw [max_eq_left (sub_nonneg.mpr h)]
  unfold clock at ht ⊢
  linarith

theorem recentered_depth {w z : ℂ} (hw : ‖w‖ < 1) (hz : ‖z‖ < 1) :
    max (radialDepth (phi w z) - log ((1-‖w‖^2)⁻¹)) 0 ≤ radialDepth z + log 4 := by
  have hw' : 0 < 1-‖w‖^2 := by nlinarith [norm_nonneg w]
  have hz' : 0 < 1-‖z‖^2 := by nlinarith [norm_nonneg z]
  have hd := norm_pos_iff.mpr (phi_denom hw hz.le)
  have hb : ‖1+conj w*z‖ ≤ 2 := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_one,norm_mul,Complex.norm_conj]
    nlinarith [norm_nonneg w]
  have hl := log_le_log (sq_pos_of_pos hd) (show ‖1+conj w*z‖^2 ≤ 4 by nlinarith)
  apply max_le
  · rw [depth_formula (phi_open hw hz),depth_formula hz,phi_balance hw hz.le,
      log_mul (jac_pos hw hz.le).ne' hz'.ne',jac,log_div hw'.ne' (sq_pos_of_pos hd).ne',log_inv]
    linarith
  · exact add_nonneg (le_max_left _ _) (log_nonneg (by norm_num))

namespace ClockData
variable (a : ClockData n p)

theorem outer_length (hw : ∀ i, ‖a.w i‖ < 1) (i : Fin (n+1)) {z : ℂ} (hz : ‖z‖ < 1) :
    max (a.depth (phi (a.w i) z) - a.onset i) 0 ≤ 5 * (radialDepth z + log 4) := by
  refine (clock_duration (show 0 ≤ radialDepth (phi (a.w i) z) from le_max_left _ _)
    (log_nonneg (diskK_ge hw i)) (show clock a.H (log (diskK a.w i)) ≤ a.onset i from
      le_max_right _ _)).trans ?_
  exact mul_le_mul_of_nonneg_left (recentered_depth (hw i) hz) (by norm_num)

#print axioms outer_length
end ClockData
end Helson
