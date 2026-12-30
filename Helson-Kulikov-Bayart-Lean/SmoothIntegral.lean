import SmoothMarginal

noncomputable section
namespace Helson
open MeasureTheory Metric
open scoped ContDiff

variable {n : ℕ} {p : ℝ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

omit [NormedSpace ℝ E] in
theorem joint_local_bound (hp : 1 < p) {F : ℂ × (Fin n → ℂ) → E}
    (cF : Continuous F) (z : ℂ) :
    ∃ C : ℝ, ∀ᵐ y ∂bergmanLaw n p, ∀ w ∈ ball z 1, ‖F (w,y)‖ ≤ C := by
  obtain ⟨C,hC⟩ := ((isCompact_closedBall z 1).prod
    (isCompact_closedBall (0 : Fin n → ℂ) 1)).bddAbove_image cF.norm.continuousOn
  refine ⟨C, ?_⟩
  filter_upwards [interior_ae n hp] with y hy
  intro w hw
  refine hC ⟨(w,y), ⟨ball_subset_closedBall hw, ?_⟩, rfl⟩
  rw [mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
  exact fun j => (hy j).le

def paramDeriv (F : ℂ × (Fin n → ℂ) → E) (a : ℂ × (Fin n → ℂ)) : ℂ →L[ℝ] E :=
  (fderiv ℝ F a).comp (ContinuousLinearMap.inl ℝ ℂ (Fin n → ℂ))

theorem integral_paramDeriv (hp : 1 < p) {F : ℂ × (Fin n → ℂ) → E}
    (dF : Differentiable ℝ F) (cD : Continuous (paramDeriv F)) (z : ℂ) :
    HasFDerivAt (fun w => ∫ y, F (w,y) ∂bergmanLaw n p)
      (∫ y, paramDeriv F (z,y) ∂bergmanLaw n p) z := by
  letI := bergman_law_probability n hp
  obtain ⟨C,hC⟩ := joint_local_bound hp cD z
  have cF (w : ℂ) : Continuous (fun y => F (w,y)) :=
    dF.continuous.comp (continuous_const.prodMk continuous_id)
  have cD' : Continuous (fun y => paramDeriv F (z,y)) :=
    cD.comp (continuous_const.prodMk continuous_id)
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F := fun w y => F (w,y)) (F' := fun w y => paramDeriv F (w,y)) (bound := fun _ => C)
    zero_lt_one (Filter.Eventually.of_forall fun w => (cF w).aestronglyMeasurable)
    (joint_cont_integrable hp (cF z)) (joint_cont_integrable hp cD').aestronglyMeasurable hC (integrable_const _) ?_
  filter_upwards with y w _
  exact (dF (w,y)).hasFDerivAt.comp w (hasFDerivAt_prodMk_left w y)

theorem integral_contDiff (hp : 1 < p) (k : ℕ) {F : ℂ × (Fin n → ℂ) → E}
    (hF : ContDiff ℝ k F) :
    ContDiff ℝ k (fun w => ∫ y, F (w,y) ∂bergmanLaw n p) := by
  letI := bergman_law_probability n hp
  induction k generalizing E with
  | zero =>
    rw [Nat.cast_zero, contDiff_zero]
    refine continuous_iff_continuousAt.mpr fun z => ?_
    obtain ⟨C,hC⟩ := joint_local_bound hp hF.continuous z
    apply continuousAt_of_dominated (bound := fun _ => C) _ _ (integrable_const _)
    · exact Filter.Eventually.of_forall fun y =>
        (hF.continuous.comp (continuous_id.prodMk continuous_const)).continuousAt
    · exact Filter.Eventually.of_forall fun w =>
        (hF.continuous.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
    · filter_upwards [ball_mem_nhds z zero_lt_one] with w hw
      exact hC.mono fun _ hy => hy w hw
  | succ k ih =>
    rw [Nat.cast_succ, contDiff_succ_iff_fderiv] at hF ⊢
    have hD : ContDiff ℝ k (paramDeriv F) := hF.2.2.clm_comp contDiff_const
    have hd := integral_paramDeriv hp hF.1 hD.continuous
    refine ⟨fun z => (hd z).differentiableAt, by simp, ?_⟩
    rw [show fderiv ℝ (fun w => ∫ y, F (w,y) ∂bergmanLaw n p) =
      (fun w => ∫ y, paramDeriv F (w,y) ∂bergmanLaw n p) from funext fun z => (hd z).fderiv]
    exact ih hD

#print axioms joint_local_bound
#print axioms integral_paramDeriv
#print axioms integral_contDiff
end Helson
