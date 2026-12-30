import AngleSplit
import PoissonReproduce
import RadialPair

noncomputable section
namespace Helson
open MeasureTheory
open scoped ComplexConjugate

theorem angle_split_integral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : ℕ} {s : ℝ} (hs : 0 < s)
    (F : (Fin (n+1) → ℝ) → E) (hF : Integrable F (angleLaw (n+1) s)) :
    (∫ t, F t ∂angleLaw (n+1) s) =
      ∫ u : Fin n → ℝ, ∫ t, F (Fin.cons t u) ∂angleMeasure s ∂angleLaw n s := by
  letI := angle_probability hs
  letI := angle_law_probability n hs
  let T := fun tu : ℝ × (Fin n → ℝ) => (Fin.cons tu.1 tu.2 : Fin (n+1) → ℝ)
  have h : MeasurePreserving T ((angleMeasure s).prod (angleLaw n s)) (angleLaw (n+1) s) :=
    angle_cons hs n
  have hi := (h.integrable_comp hF.aestronglyMeasurable).mpr hF
  have e := integral_map h.measurable.aemeasurable
    (show AEStronglyMeasurable F (Measure.map T ((angleMeasure s).prod (angleLaw n s))) by
      rw [h.map_eq]; exact hF.aestronglyMeasurable)
  rw [h.map_eq] at e
  exact e.trans (integral_prod_symm _ hi)

theorem poisson_polynomial {n : ℕ} {s : ℝ} (hs : 0 < s)
    (P : MvPolynomial (Fin n) ℂ) (y : Fin n → ℂ) :
    (∫ t, MvPolynomial.eval (spin t y) P ∂angleLaw n s) = radialEval P s y := by
  induction n with
  | zero =>
    letI := angle_law_probability 0 hs
    have he (t : Fin 0 → ℝ) : spin t y = fun j => (Real.exp (-s) : ℂ) * y j := Subsingleton.elim _ _
    simp [he, radialEval]
  | succ n ih =>
    let v : ℂ := Real.exp (-s)
    let b : Fin n → ℂ := fun j => y j.succ
    obtain ⟨R,hR⟩ := exists_fiber P (v * y 0)
    have he : radialEval P s y = radialEval R s b := by
      unfold radialEval
      rw [← hR]
      apply congrArg (fun x => MvPolynomial.eval x P)
      funext i
      cases i using Fin.cases <;> simp [v,b]
    have hi : Integrable (fun t => MvPolynomial.eval (spin t y) P) (angleLaw (n+1) s) := by
      have cs : Continuous (fun t => spin t y) := by unfold spin; fun_prop
      exact (spin_integrable hs _ P.continuous_eval.norm y).mono'
        (P.continuous_eval.comp cs).aestronglyMeasurable (Filter.Eventually.of_forall fun _ => le_rfl)
    rw [he, ← ih R b, angle_split_integral hs _ hi]
    apply integral_congr_ae
    filter_upwards with u
    obtain ⟨Q,hQ⟩ := exists_head_poly P (y 0) (spin u b)
    change (∫ t, MvPolynomial.eval (spin (Fin.cons t u) y) P ∂angleMeasure s) =
      MvPolynomial.eval (spin u b) R
    rw [← hR, hQ v]
    refine Eq.trans ?_ (poisson_reproduce hs (fun x => Q.eval x) Q.differentiable.diffContOnCl)
    apply integral_congr_ae
    filter_upwards with t
    simp only [spin_cons, ← hQ, b]

def poissonPair {n : ℕ} (p κ : ℝ) (P : MvPolynomial (Fin n) ℂ) (s : ℝ) : ℂ :=
  ∫ y, conj (((‖MvPolynomial.eval y P‖^(κ-2) : ℝ) : ℂ) * MvPolynomial.eval y P) *
    (∫ t, MvPolynomial.eval (spin t y) P ∂angleLaw n s) ∂bergmanLaw n p

theorem poissonPair_norm {n : ℕ} (p κ : ℝ) (P : MvPolynomial (Fin n) ℂ) {s : ℝ} (hs : 0 < s) :
    ‖poissonPair p κ P s‖ = radialPair p κ P s := by
  unfold poissonPair
  simp_rw [poisson_polynomial hs]
  rfl

#print axioms angle_split_integral
#print axioms poisson_polynomial
#print axioms poissonPair_norm
end Helson
