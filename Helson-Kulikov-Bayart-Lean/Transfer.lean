import Means

noncomputable section
namespace Helson
open MeasureTheory

/-- Pull back an integrable test along a map carrying one weighted measure to another. -/
theorem density_transfer {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} {q : X → ℝ} {g : Y → ℝ} {f : X → Y}
    (mf : Measurable f)
    (hm : Measure.map f (μ.withDensity fun x => ENNReal.ofReal (q x)) =
          ν.withDensity fun y => ENNReal.ofReal (g y))
    (mq : Measurable q) (hq : ∀ x, 0 ≤ q x) (mg : Measurable g) (hg : ∀ y, 0 ≤ g y)
    (F : Y → ℝ) (mF : Measurable F) (iF : Integrable (fun y => g y * F y) ν) :
    Integrable (fun x => q x * F (f x)) μ ∧
    (∫ x, q x * F (f x) ∂μ) = ∫ y, g y * F y ∂ν := by
  have hf := mf.aemeasurable (μ := μ.withDensity fun x => ENNReal.ofReal (q x))
  have h₁ := integrable_map_measure mF.aestronglyMeasurable hf
  have h₂ := integral_map hf mF.aestronglyMeasurable
  have tq : ∀ᵐ x ∂μ, ENNReal.ofReal (q x) < ⊤ :=
    Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  have tg : ∀ᵐ y ∂ν, ENNReal.ofReal (g y) < ⊤ :=
    Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  rw [hm, integrable_withDensity_iff_integrable_smul' mg.ennreal_ofReal tg,
    integrable_withDensity_iff_integrable_smul' mq.ennreal_ofReal tq] at h₁
  rw [hm, integral_withDensity_eq_integral_toReal_smul mg.ennreal_ofReal tg,
    integral_withDensity_eq_integral_toReal_smul mq.ennreal_ofReal tq] at h₂
  simp only [ENNReal.toReal_ofReal (hq _), ENNReal.toReal_ofReal (hg _),
    smul_eq_mul, Function.comp_apply] at h₁ h₂
  exact ⟨h₁.mp iF, h₂.symm⟩

#print axioms density_transfer
end Helson
