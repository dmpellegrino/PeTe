import Interior

noncomputable section
namespace Helson
open MeasureTheory Finset

theorem disk_interior {p : ℝ} (_hp : 1 < p) : ∀ᵐ z ∂bergman p, ‖z‖ < 1 := by
  unfold bergman
  apply Filter.Eventually.filter_mono (withDensity_absolutelyContinuous _ _).ae_le
  rw [diskArea_open]
  filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with z hz
  rwa [Metric.mem_ball, dist_zero_right] at hz

theorem bergman_coordinate {n : ℕ} {p : ℝ} (hp : 1 < p) (j : Fin n) :
    MeasurePreserving (fun y => y j) (bergmanLaw n p) (bergman p) := by
  letI := bergman_probability hp
  refine ⟨measurable_pi_apply j, ?_⟩
  ext s hs
  rw [Measure.map_apply (measurable_pi_apply j) hs]
  change Measure.pi (fun _ : Fin n => bergman p) (Function.eval j ⁻¹' s) = _
  rw [← Set.univ_pi_update_univ, Measure.pi_pi, Finset.prod_eq_single_of_mem j (mem_univ _)]
  · simp
  · intro k _ hk
    simp [Function.update_of_ne hk]

theorem product_log_integrable (n : ℕ) {p : ℝ} (hp : 1 < p)
    (h : Integrable (fun z => Real.log (diskV p z)) (bergman p)) :
    Integrable (fun y => Real.log (∏ j, diskV p (y j))) (bergmanLaw n p) := by
  have hi (j : Fin n) :
      Integrable (fun y => Real.log (diskV p (y j))) (bergmanLaw n p) :=
    ((bergman_coordinate hp j).integrable_comp h.aestronglyMeasurable).mpr h
  apply (integrable_finset_sum univ (fun j _ => hi j)).congr
  filter_upwards [interior_ae n hp] with y hy
  exact (Real.log_prod univ (fun j => diskV p (y j)) (fun j _ => (diskV_pos p (hy j)).ne')).symm

#print axioms disk_interior
#print axioms bergman_coordinate
#print axioms product_log_integrable
end Helson
