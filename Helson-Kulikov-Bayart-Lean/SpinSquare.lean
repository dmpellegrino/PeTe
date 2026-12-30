import SpinBounds

noncomputable section
namespace Helson
open MeasureTheory

variable {n : ℕ}

def angleAvg (s : ℝ) (f : (Fin n → ℂ) → ℝ) (y : Fin n → ℂ) :=
  ∫ t, f (spin t y) ∂angleLaw n s

theorem angleAvg_cont {s : ℝ} (hs : 0 < s) {f : (Fin n → ℂ) → ℝ} (cf : Continuous f) :
    Continuous (angleAvg s f) := by
  letI := angle_law_probability n hs
  refine continuous_iff_continuousAt.mpr fun y₀ => ?_
  obtain ⟨C,hC⟩ := (isCompact_closedBall (0 : Fin n → ℂ) (‖y₀‖+1)).bddAbove_image
    cf.norm.continuousOn
  unfold angleAvg
  apply continuousAt_of_dominated (bound := fun _ => C) _ _ (integrable_const _)
  · exact Filter.Eventually.of_forall fun t =>
      (cf.comp (show Continuous (spin t) by unfold spin; fun_prop)).continuousAt
  · exact Filter.Eventually.of_forall fun y => (spin_integrable hs f cf y).aestronglyMeasurable
  · filter_upwards [Metric.closedBall_mem_nhds y₀ zero_lt_one] with y hy
    apply Filter.Eventually.of_forall
    intro t
    refine hC ⟨spin t y, ?_, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    rw [Metric.mem_closedBall] at hy
    have ht := dist_triangle y y₀ 0
    rw [dist_zero_right, dist_zero_right] at ht
    exact (spin_norm_le t y).trans (by linarith)

theorem avg_pair_integrable {p s : ℝ} (hp : 1 < p) (hs : 0 < s)
    {f g : (Fin n → ℂ) → ℝ} (cf : Continuous f) (cg : Continuous g) :
    Integrable (fun x : PairSpace n => f x.1 * g (spin x.2 x.1)) (paired (bergmanLaw n p) s) := by
  letI := bergman_law_probability n hp
  letI := angle_law_probability n hs
  letI : IsFiniteMeasure (paired (bergmanLaw n p) s) := by unfold paired; infer_instance
  obtain ⟨C,hC⟩ := joint_bdd hp cf.norm
  obtain ⟨D,hD⟩ := joint_bdd hp cg.norm
  have hfst := (paired_fst (bergmanLaw n p) hs).quasiMeasurePreserving
  have hswap := (bergman_exchange (n := n) hp hs).quasiMeasurePreserving
  have hc : Continuous (fun x : PairSpace n => f x.1 * g (spin x.2 x.1)) :=
    (cf.comp continuous_fst).mul
      (cg.comp (show Continuous (fun x : PairSpace n => spin x.2 x.1) by unfold spin; fun_prop))
  apply (integrable_const (C*D)).mono' hc.aestronglyMeasurable
  filter_upwards [hfst.ae hC, hswap.ae (hfst.ae hD)] with x hx hy
  rw [norm_mul]
  exact mul_le_mul hx hy (norm_nonneg _) ((norm_nonneg _).trans hx)

theorem avg_pair_integral {p s : ℝ} (hp : 1 < p) (hs : 0 < s)
    {f g : (Fin n → ℂ) → ℝ} (cf : Continuous f) (cg : Continuous g) :
    (∫ x : PairSpace n, f x.1 * g (spin x.2 x.1) ∂paired (bergmanLaw n p) s) =
      ∫ y, f y * angleAvg s g y ∂bergmanLaw n p := by
  letI := bergman_law_probability n hp
  letI := angle_law_probability n hs
  rw [paired, integral_prod _ (avg_pair_integrable hp hs cf cg)]
  simp only [integral_const_mul, angleAvg]

theorem avg_adjoint {p s : ℝ} (hp : 1 < p) (hs : 0 < s) {f g : (Fin n → ℂ) → ℝ}
    (cf : Continuous f) (cg : Continuous g) :
    (∫ y, angleAvg s f y * g y ∂bergmanLaw n p) = ∫ y, f y * angleAvg s g y ∂bergmanLaw n p := by
  have h := (bergman_exchange (n := n) hp hs).integral_comp'
    (fun x : PairSpace n => f x.1 * g (spin x.2 x.1))
  simp_rw [mul_comm (angleAvg s f _) (g _)]
  rw [← avg_pair_integral hp hs cg cf, ← avg_pair_integral hp hs cf cg, ← h]
  apply integral_congr_ae
  filter_upwards with x
  change g x.1 * f (spin x.2 x.1) = f (spin x.2 x.1) * g (spin (-x.2) (spin x.2 x.1))
  rw [spin_cancel, mul_comm]

#print axioms angleAvg_cont
#print axioms avg_pair_integrable
#print axioms avg_pair_integral
#print axioms avg_adjoint
end Helson
