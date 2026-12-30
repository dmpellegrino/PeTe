import CircleMean
import DiskMap

noncomputable section
namespace Helson
open MeasureTheory

theorem shifted_mean {p : ℝ} (hp : 1 < p) {w : ℂ} (hw : ‖w‖ < 1) (t : ℝ) :
    (∫ z, shift w (turn t (phi w z)) ∂bergman p) = shift w (turn t w) := by
  let F := fun z => shift w (turn t (phi w z))
  have mf : Measurable F := by unfold F shift turn phi; fun_prop
  have hd (z : ℂ) (hz : ‖z‖ ≤ 1) : ‖turn t (phi w z)‖ ≤ 1 := by
    rw [turn_norm]
    exact phi_disk hw hz
  have df : DifferentiableOn ℂ F (Metric.closedBall 0 1) := by
    intro z hz
    rw [Metric.mem_closedBall, dist_zero_right] at hz
    have ht : DifferentiableAt ℂ (fun x => turn t (phi w x)) z := by
      exact (phi_deriv hw hz).differentiableAt.const_mul _
    have he : shift w = phi (-w) := by
      funext x
      simp only [shift, phi, map_neg, neg_mul, sub_eq_add_neg, add_comm x]
    have h := (phi_deriv (show ‖-w‖ < 1 by rwa [norm_neg]) (hd z hz)).differentiableAt
    unfold F
    rw [he]
    exact (h.comp z ht).differentiableWithinAt
  have bf (z : ℂ) (hz : ‖z‖ ≤ 1) : ‖F z‖ ≤ 1 := shift_disk hw (hd z hz)
  have h := bergman_mean hp F mf df bf
  rw [show F 0 = shift w (turn t w) by simp [F, phi]] at h
  exact h

#print axioms shifted_mean
end Helson
