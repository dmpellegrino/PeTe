import Means

noncomputable section
namespace Helson
open MeasureTheory Finset

theorem interior_ae (n : ℕ) {p : ℝ} (hp : 1 < p) :
    ∀ᵐ y ∂bergmanLaw n p, ∀ j, ‖y j‖ < 1 := by
  letI := bergman_probability hp
  have hd : ∀ᵐ z ∂bergman p, ‖z‖ < 1 := by
    unfold bergman
    apply Filter.Eventually.filter_mono (withDensity_absolutelyContinuous _ _).ae_le
    rw [diskArea_open]
    filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with z hz
    rwa [Metric.mem_ball, dist_zero_right] at hz
  refine ae_all_iff.mpr fun j => ?_
  exact (Measure.tendsto_eval_ae_ae (μ := fun _ : Fin n => bergman p) (i := j)).eventually hd

def diskV (p : ℝ) (z : ℂ) := (1-‖z‖^2)^p

theorem diskV_pos (p : ℝ) {z : ℂ} (hz : ‖z‖ < 1) : 0 < diskV p z :=
  Real.rpow_pos_of_pos (by nlinarith [norm_nonneg z]) p

theorem log_tensor {n : ℕ} (g : Fin n → ℂ → ℝ) (p : ℝ) (q : ℝ) (y : Fin n → ℂ)
    (hq : 0 ≤ q) (h : 0 < q → ∀ j, 0 < g j (y j)) (hy : ∀ j, ‖y j‖ < 1) :
    q * Real.log (q / tensorDensity g y) =
      ent q (∏ j, diskV p (y j)) - ∑ j, q * Real.log (g j (y j) * diskV p (y j)) := by
  rcases hq.eq_or_lt with he|hp
  · simp [← he, ent]
  have hg := h hp
  have ht : 0 < tensorDensity g y := prod_pos fun j _ => hg j
  have hv : 0 < ∏ j, diskV p (y j) := prod_pos fun j _ => diskV_pos p (hy j)
  have hs : (∑ j, Real.log (g j (y j) * diskV p (y j))) =
      Real.log (tensorDensity g y) + Real.log (∏ j, diskV p (y j)) := by
    rw [← Real.log_prod univ (fun j => g j (y j) * diskV p (y j))
      (fun j _ => (mul_pos (hg j) (diskV_pos p (hy j))).ne'), prod_mul_distrib,
      ← Real.log_mul ht.ne' hv.ne']
    rfl
  rw [Real.log_div hp.ne' ht.ne', ent, Real.log_mul hp.ne' hv.ne', ← Finset.mul_sum, hs]
  ring

#print axioms interior_ae
#print axioms diskV_pos
#print axioms log_tensor
end Helson
