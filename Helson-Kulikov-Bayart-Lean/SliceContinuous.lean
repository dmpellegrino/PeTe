import Interior

noncomputable section
namespace Helson
open MeasureTheory

theorem slice_continuous {n : ℕ} {p : ℝ} (hp : 1 < p) (q : (Fin n → ℂ) → ℝ)
    (cq : Continuous q) (j : Fin n) :
    Continuous (fun z : ℂ => ∫ y, q (Function.update y j z) ∂bergmanLaw n p) := by
  letI := bergman_law_probability n hp
  have hc : Continuous (fun yz : (Fin n → ℂ) × ℂ => q (Function.update yz.1 j yz.2)) :=
    cq.comp (continuous_update j)
  refine continuous_iff_continuousAt.mpr fun z₀ => ?_
  obtain ⟨C,hC⟩ := ((isCompact_closedBall (0 : Fin n → ℂ) 1).prod
    (isCompact_closedBall z₀ 1)).bddAbove_image hc.norm.continuousOn
  apply continuousAt_of_dominated (bound := fun _ => C) _ _ (integrable_const _)
  · exact Filter.Eventually.of_forall fun y =>
      (hc.comp (continuous_const.prodMk continuous_id)).continuousAt
  · exact Filter.Eventually.of_forall fun z =>
      (hc.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable
  · filter_upwards [Metric.closedBall_mem_nhds z₀ zero_lt_one] with z hz
    filter_upwards [interior_ae n hp] with y hy
    have h : y ∈ Metric.closedBall (0 : Fin n → ℂ) 1 := by
      rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
      exact fun i => (hy i).le
    exact hC ⟨(y,z), ⟨h,hz⟩, rfl⟩

#print axioms slice_continuous
end Helson
