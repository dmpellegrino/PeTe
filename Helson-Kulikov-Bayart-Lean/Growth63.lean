import Differentiation63
import Compare63
import Pos63
noncomputable section
namespace Helson
open MeasureTheory Real MvPolynomial
variable {n m : ℕ} {p r b a : ℝ}

theorem path_ne63 (r p : ℝ) {P : MvPolynomial (Fin n) ℂ} (hP : P ≠ 0) :
    path63 r P p ≠ 0 := by
  intro h
  apply hP
  ext j
  have e := path63_coeff r p P j
  rw [h,coeff_zero] at e
  simpa using (mul_eq_zero.mp e.symm).resolve_left
    (Complex.ofReal_ne_zero.mpr (exp_pos _).ne')

theorem growth63 (hr : 1 ≤ r) (hb : 1 < b) (hba : b ≤ a) (ha : r*a ≤ 2)
    (P : MvPolynomial (Fin n) ℂ) (hm : P.IsHomogeneous m) (hP : P ≠ 0) :
    log (mass63 r P a)/(r*a) - log (mass63 r P b)/(r*b) ≤
    multiplierConstant/2 * ((a-1)*log (exp 2/(a-1))) := by
  have hr0 : 0 ≤ r := by linarith
  have ha0 : 0 ≤ a := by linarith
  apply compare63 hr hb hba ((le_mul_of_one_le_left ha0 hr).trans ha)
  intro p h
  have hp := hb.trans_le h.1
  have hk := hp.trans_le (le_mul_of_one_le_left (by linarith : 0 ≤ p) hr)
  have hu := (mul_le_mul_of_nonneg_left h.2 hr0).trans ha
  have hz := mass_pos63 hp hk _ (path_ne63 r p hP)
  exact slope63 hr hp hu _ (path63_homogeneous r p hm) rfl hz (mass_deriv63 hr hp P)

def sampleConstant63 : ℝ := min (1/4) (1/multiplierConstant)

theorem endpoint_coeff63 (hr : 1 ≤ r) (he : r*a = 2)
    (P : MvPolynomial (Fin n) ℂ) (j : Fin n →₀ ℕ) :
    ‖coeff j (path63 r P a)‖^2 =
      W (a-1) sampleConstant63 (fun i => j i) * ‖coeff j P‖^2 := by
  rw [path63_coeff,norm_mul,Complex.norm_real,Real.norm_of_nonneg (exp_pos _).le,mul_pow]
  congr 1
  unfold W
  rw [sq,← exp_add,← two_mul,← intervalIntegral.integral_const_mul,show 1+(a-1)=a by ring]
  congr 1
  have e : a = 2/r := (eq_div_iff (by linarith : r ≠ 0)).mpr (by rw [mul_comm]; exact he)
  apply intervalIntegral.integral_congr
  intro t _
  unfold density sampleRate sampleConstant63
  rw [show 1+(a-1)=2/r by linarith]
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

#print axioms growth63
#print axioms endpoint_coeff63
end Helson
