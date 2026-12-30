import Means

noncomputable section
namespace Helson
open MeasureTheory

theorem ent_integrable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {q v : X → ℝ} (mq : Measurable q) (hq : ∀ x, 0 ≤ q x)
    (bq : ∃ M : ℝ, ∀ᵐ x ∂μ, q x ≤ M)
    (iv : Integrable (fun x => Real.log (v x)) μ) (hv : ∀ᵐ x ∂μ, 0 < v x) :
    Integrable (fun x => ent (q x) (v x)) μ := by
  obtain ⟨M, hM⟩ := bq
  have qb : ∀ᵐ x ∂μ, ‖q x‖ ≤ M := by
    filter_upwards [hM] with x hx
    rwa [Real.norm_eq_abs, abs_of_nonneg (hq x)]
  have i₁ : Integrable (fun x => q x * Real.log (q x)) μ := by
    obtain ⟨C,hC⟩ := (isCompact_Icc (a := (0:ℝ)) (b := M)).bddAbove_image
      Real.continuous_mul_log.norm.continuousOn
    apply (integrable_const C).mono' (Real.continuous_mul_log.measurable.comp mq).aestronglyMeasurable
    filter_upwards [hM] with x hx
    exact hC ⟨q x, ⟨hq x, hx⟩, rfl⟩
  refine (i₁.add (iv.bdd_mul' mq.aestronglyMeasurable qb)).congr ?_
  filter_upwards [hv] with x hx
  by_cases hz : q x = 0
  · simp [ent, hz]
  simp only [Pi.add_apply, ent, Real.log_mul hz hx.ne', mul_add]

#print axioms ent_integrable
end Helson
