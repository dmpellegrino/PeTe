import Means

noncomputable section
namespace Helson
open MeasureTheory
open scoped ComplexConjugate

def radialPair {n : ℕ} (p κ : ℝ) (P : MvPolynomial (Fin n) ℂ) (s : ℝ) : ℝ :=
  ‖∫ y, conj (((‖MvPolynomial.eval y P‖^(κ-2) : ℝ) : ℂ) * MvPolynomial.eval y P) *
    MvPolynomial.eval (fun j => (Real.exp (-s) : ℂ) * y j) P ∂bergmanLaw n p‖

theorem radialPair_meas {n : ℕ} {p : ℝ} (hp : 1 < p) (κ : ℝ) (P : MvPolynomial (Fin n) ℂ) :
    Measurable (radialPair p κ P) := by
  letI := bergman_law_probability n hp
  have hP : Measurable (fun x : ℝ × (Fin n → ℂ) => MvPolynomial.eval x.2 P) :=
    P.continuous_eval.measurable.comp measurable_snd
  have hD : Measurable (fun x : ℝ × (Fin n → ℂ) =>
      MvPolynomial.eval (fun j => (Real.exp (-x.1) : ℂ) * x.2 j) P) :=
    P.continuous_eval.measurable.comp
      (show Measurable (fun x : ℝ × (Fin n → ℂ) => fun j => (Real.exp (-x.1) : ℂ) * x.2 j)
        by fun_prop)
  unfold radialPair
  apply Measurable.norm
  apply StronglyMeasurable.measurable
  apply StronglyMeasurable.integral_prod_right
  apply Measurable.stronglyMeasurable
  unfold Function.uncurry
  refine Measurable.mul ?_ hD
  apply Complex.continuous_conj.measurable.comp
  fun_prop

#print axioms radialPair_meas
end Helson
