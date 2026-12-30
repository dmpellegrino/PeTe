import PowerTangent

noncomputable section
namespace Helson
open MeasureTheory

variable {n : ℕ} {p κ : ℝ}

theorem joint_cont_integrable {E : Type*} [NormedAddCommGroup E] (hp : 1 < p)
    {f : (Fin n → ℂ) → E} (cf : Continuous f) : Integrable f (bergmanLaw n p) := by
  letI := bergman_law_probability n hp
  obtain ⟨C,hC⟩ := joint_bdd hp cf.norm
  exact (integrable_const C).mono' cf.aestronglyMeasurable hC

theorem dual_bdd (hp : 1 < p) (hk : 1 < κ) {f : (Fin n → ℂ) → ℂ} (cf : Continuous f) :
    Measurable (fun y => powerDual κ (f y)) ∧
    ∃ C : ℝ, ∀ᵐ y ∂bergmanLaw n p, ‖powerDual κ (f y)‖ ≤ C := by
  constructor
  · unfold powerDual
    apply Complex.continuous_conj.measurable.comp
    have mf := cf.measurable
    fun_prop
  · simp only [powerDual_norm hk]
    exact joint_bdd hp (cf.norm.rpow_const fun _ => Or.inr (by linarith))

theorem dual_eval_integrable (hp : 1 < p) (hk : 1 < κ)
    {f g : (Fin n → ℂ) → ℂ} (cf : Continuous f) (cg : Continuous g) :
    Integrable (fun y => powerDual κ (f y) * g y) (bergmanLaw n p) := by
  have hi := joint_cont_integrable hp
    ((cf.norm.rpow_const (fun _ => Or.inr (by linarith : 0 ≤ κ-1))).mul cg.norm)
  apply hi.mono' ((dual_bdd hp hk cf).1.mul cg.measurable).aestronglyMeasurable
  filter_upwards with y
  rw [norm_mul, powerDual_norm hk]

theorem integral_support (hp : 1 < p) (hk : 1 < κ)
    {f g : (Fin n → ℂ) → ℂ} (cf : Continuous f) (cg : Continuous g) :
    κ * (∫ y, powerDual κ (f y) * g y ∂bergmanLaw n p).re +
      (1-κ) * (∫ y, ‖f y‖^κ ∂bergmanLaw n p) ≤
      ∫ y, ‖g y‖^κ ∂bergmanLaw n p := by
  have hD := dual_eval_integrable hp hk cf cg
  have hF := joint_cont_integrable hp (cf.norm.rpow_const (fun _ => Or.inr (by linarith : 0 ≤ κ)))
  have hG := joint_cont_integrable hp (cg.norm.rpow_const (fun _ => Or.inr (by linarith : 0 ≤ κ)))
  have h := integral_mono ((hD.re.const_mul κ).add (hF.const_mul (1-κ))) hG
    (fun y => power_tangent hk (f y) (g y))
  simp only [Pi.add_apply] at h
  rw [integral_add (hD.re.const_mul _) (hF.const_mul _), integral_const_mul,
    integral_const_mul, integral_re hD] at h
  exact h

#print axioms joint_cont_integrable
#print axioms dual_bdd
#print axioms dual_eval_integrable
#print axioms integral_support
end Helson
