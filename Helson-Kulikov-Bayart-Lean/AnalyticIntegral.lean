import AnalyticSlice

noncomputable section
namespace Helson
open MeasureTheory MvPolynomial
variable {n : ℕ} {p κ : ℝ}

theorem weighted_eval_integrable (hp : 1 < p) (P : MvPolynomial (Fin n) ℂ)
    (j : Fin n) (x : ℂ) (c : (Fin n → ℂ) → ℂ) (mc : Measurable c)
    {B : ℝ} (bc : ∀ᵐ y ∂bergmanLaw n p, ‖c y‖ ≤ B) :
    Integrable (fun y => c y * eval (Function.update y j x) P) (bergmanLaw n p) := by
  letI := bergman_law_probability n hp
  have he : Continuous (fun y : Fin n → ℂ => eval (Function.update y j x) P) :=
    P.continuous_eval.comp (continuous_id.update j continuous_const)
  obtain ⟨M,bM⟩ := joint_bdd hp he.norm
  apply (integrable_const (B*M)).mono' (mc.mul he.measurable).aestronglyMeasurable
  filter_upwards [bc,bM] with y hy hm
  rw [norm_mul]
  exact mul_le_mul hy hm (norm_nonneg _) ((norm_nonneg _).trans hy)

/-- Integration in the remaining coordinates preserves polynomial dependence on the
selected coordinate. A factor involving any other coordinate is absorbed into the weight. -/
theorem weighted_eval_diff (hp : 1 < p) (P : MvPolynomial (Fin n) ℂ)
    (j : Fin n) (c : (Fin n → ℂ) → ℂ) (mc : Measurable c)
    {B : ℝ} (bc : ∀ᵐ y ∂bergmanLaw n p, ‖c y‖ ≤ B) :
    Differentiable ℂ (fun x : ℂ => ∫ y, c y * eval (Function.update y j x) P
      ∂bergmanLaw n p) := by
  induction P using MvPolynomial.induction_on generalizing c with
  | C a =>
    simp only [eval_C]
    exact differentiable_const _
  | add P Q hP hQ =>
    have he (x : ℂ) : (∫ y, c y * eval (Function.update y j x) (P+Q) ∂bergmanLaw n p) =
        (∫ y, c y * eval (Function.update y j x) P ∂bergmanLaw n p) +
        ∫ y, c y * eval (Function.update y j x) Q ∂bergmanLaw n p := by
      simp only [map_add, mul_add]
      exact integral_add (weighted_eval_integrable hp P j x c mc bc)
        (weighted_eval_integrable hp Q j x c mc bc)
    simp_rw [he]
    exact (hP c mc bc).add (hQ c mc bc)
  | mul_X P i hP =>
    by_cases hj : i = j
    · subst i
      simp only [map_mul, eval_X, Function.update_self, ← mul_assoc, integral_mul_const]
      exact (hP c mc bc).mul differentiable_id
    · let d := fun y : Fin n → ℂ => c y * y i
      have md : Measurable d := mc.mul (measurable_pi_apply i)
      have bd : ∀ᵐ y ∂bergmanLaw n p, ‖d y‖ ≤ B := by
        filter_upwards [bc, interior_ae n hp] with y hy hy'
        rw [show d y = c y * y i from rfl, norm_mul]
        exact (mul_le_of_le_one_right (norm_nonneg _) (hy' i).le).trans hy
      have he (x : ℂ) (y : Fin n → ℂ) :
          c y * eval (Function.update y j x) (P * X i) =
          d y * eval (Function.update y j x) P := by
        rw [map_mul, eval_X, Function.update_of_ne hj]
        unfold d
        ring
      simp_rw [he]
      exact hP d md bd

theorem analyticSlice_integral (hp : 1 < p) (_hk : 1 < κ) (P : MvPolynomial (Fin n) ℂ)
    (j : Fin n) {w : ℂ} (hw : ‖w‖ < 1) (c : (Fin n → ℂ) → ℂ) (mc : Measurable c)
    {B : ℝ} (bc : ∀ᵐ y ∂bergmanLaw n p, ‖c y‖ ≤ B) :
    DifferentiableOn ℂ (fun z => ∫ y, c y * analyticSlice p κ P j w z y ∂bergmanLaw n p)
      (Metric.closedBall 0 1) := by
  have hd : DifferentiableOn ℂ (phi w) (Metric.closedBall 0 1) := by
    intro z hz
    rw [Metric.mem_closedBall, dist_zero_right] at hz
    exact (phi_deriv hw hz).differentiableAt.differentiableWithinAt
  have he (z : ℂ) (y : Fin n → ℂ) : c y * analyticSlice p κ P j w z y =
      sliceFactor p κ w z * (c y * eval (Function.update y j (phi w z)) P) := by
    rw [analyticSlice, mul_left_comm]
  simp_rw [he, integral_const_mul]
  exact (sliceFactor_diff p κ hw).mul
    ((weighted_eval_diff hp P j c mc bc).comp_differentiableOn hd)

#print axioms weighted_eval_integrable
#print axioms weighted_eval_diff
#print axioms analyticSlice_integral
end Helson
