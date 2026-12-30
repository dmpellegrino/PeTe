import Integrand63
import TiltDeriv63
import Power63
import Path63
import Tilt63
noncomputable section
namespace Helson
open MeasureTheory Real MvPolynomial
variable {n : ℕ} {p r b : ℝ}

def mass63 (r : ℝ) (P : MvPolynomial (Fin n) ℂ) (t : ℝ) :=
  ∫ y, polynomialDensity (r*t) (path63 r P t) y ∂bergmanLaw n t

theorem point63 (hb : 1 < b) (hr : 1 ≤ r) (hp : 1 < p)
    (P : MvPolynomial (Fin n) ℂ) (y : Fin n → ℂ) (hy : ∀ j, ‖y j‖ < 1) :
    HasDerivAt (fun t => tilt63 b t y * polynomialDensity (r*t) (path63 r P t) y)
      (tilt63 b p y * integrand63 p (r*p) (path63 r P p) y) p := by
  have hk := hp.trans_le (le_mul_of_one_le_left (by linarith : 0 ≤ p) hr)
  have h := (tilt_deriv63 hb hp y hy).mul (power_deriv63 hk (path63_deriv hr hp P y))
  have hv : 0 < ∏ j, diskV p (y j) := Finset.prod_pos fun j _ => diskV_pos p (hy j)
  unfold integrand63 polynomialDensity
  rw [← point_identity63 hp hr hv n]
  exact h

theorem meas63 (p κ : ℝ) (P : MvPolynomial (Fin n) ℂ) :
    Measurable (integrand63 p κ P) := by
  have c := P.continuous_eval.measurable
  have d := (weightedOp62 p P).continuous_eval.measurable
  have h : Measurable (fun y => powerDual κ (eval y P)) := by
    unfold powerDual
    apply Complex.continuous_conj.measurable.comp
    fun_prop
  have he := Complex.continuous_re.measurable.comp (h.mul d)
  unfold integrand63 ent polynomialDensity diskV
  apply Measurable.div_const
  apply Measurable.add
  · fun_prop
  · exact he.div_const _

#print axioms point63
end Helson
