import MeanBound

noncomputable section
namespace Helson
open MeasureTheory

theorem two_centers {p : ℝ} (hp : 1 < p) (g : ℂ → ℝ) (mg : Measurable g)
    (ng : ∫ z, g z ∂bergman p = 1) {w u : ℂ} (hw : ‖w‖ < 1) (hu : ‖u‖ < 1) :
    ‖shift w u‖ ≤ errorL1 p g w + errorL1 p g u := by
  let I := ∫ z, g z • shift w z ∂bergman p
  have mF : Measurable (shift w) := by unfold shift; fun_prop
  have bF : ∀ z, ‖z‖ ≤ 1 → ‖shift w z‖ ≤ 1 := fun _ => shift_disk hw
  have test (v : ℂ) (hv : ‖v‖ < 1) : ‖shift w v - I‖ ≤ errorL1 p g v := by
    have df : DifferentiableOn ℂ (fun z => shift w (phi v z)) (Metric.closedBall 0 1) := by
      have he : shift w = phi (-w) := by
        funext x
        simp only [shift, phi, map_neg, neg_mul, sub_eq_add_neg, add_comm x]
      rw [he]
      intro z hz
      rw [Metric.mem_closedBall, dist_zero_right] at hz
      have hd := phi_deriv (show ‖-w‖ < 1 by rwa [norm_neg]) (phi_disk hv hz)
      exact (hd.differentiableAt.comp z (phi_deriv hv hz).differentiableAt).differentiableWithinAt
    have hm := bergman_mean hp (fun z => shift w (phi v z))
      (mF.comp (by unfold phi; fun_prop : Measurable (phi v))) df
      (fun z hz => bF _ (phi_disk hv hz))
    have h := recentered_test hp g mg ng hv (shift w) mF bF
    rw [hm] at h
    simp only [show phi v 0 = v by simp [phi]] at h
    exact h
  have hi := test w hw
  rw [show shift w w = 0 by simp [shift], zero_sub, norm_neg] at hi
  calc
    _ = ‖I + (shift w u - I)‖ := by rw [add_sub_cancel]
    _ ≤ _ := (norm_add_le _ _).trans (add_le_add hi (test u hu))

#print axioms two_centers
end Helson
