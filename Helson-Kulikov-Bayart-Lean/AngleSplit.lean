import AngleCons
import SpinBounds
import FiberPolynomial
import PolySlice

noncomputable section
namespace Helson
open MeasureTheory

theorem angle_split {n : ℕ} {s : ℝ} (hs : 0 < s)
    (F : (Fin (n+1) → ℝ) → ℝ) (hF : Integrable F (angleLaw (n+1) s)) :
    Integrable (fun u : Fin n → ℝ => ∫ t, F (Fin.cons t u) ∂angleMeasure s) (angleLaw n s) ∧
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
  exact ⟨hi.integral_prod_right, e.trans (integral_prod_symm _ hi)⟩

theorem exists_head_poly {n : ℕ} (P : MvPolynomial (Fin (n+1)) ℂ)
    (z : ℂ) (y : Fin n → ℂ) :
    ∃ Q : Polynomial ℂ, ∀ u : ℂ, MvPolynomial.eval (Fin.cons (u*z) y) P = Q.eval u := by
  obtain ⟨R,hR⟩ := exists_slice P 0 (Fin.cons 0 y)
  refine ⟨R.comp (Polynomial.X * Polynomial.C z), fun u => ?_⟩
  have e : Function.update (Fin.cons 0 y : Fin (n+1) → ℂ) 0 (u*z) = Fin.cons (u*z) y := by
    funext i
    cases i using Fin.cases <;> simp
  rw [Polynomial.eval_comp, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C,
    ← hR, e]

theorem spin_cons {n : ℕ} (t : ℝ) (u : Fin n → ℝ) (y : Fin (n+1) → ℂ) :
    spin (Fin.cons t u) y =
      Fin.cons (Complex.exp (t*Complex.I) * y 0) (spin u (fun j => y j.succ)) := by
  funext i
  cases i using Fin.cases <;> simp [spin]

#print axioms angle_split
#print axioms exists_head_poly
#print axioms spin_cons
end Helson
