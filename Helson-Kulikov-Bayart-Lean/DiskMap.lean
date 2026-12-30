import Means
noncomputable section
namespace Helson
open scoped ComplexConjugate

def phi (w z : ℂ) := (w+z)/(1+conj w*z)
def jac (w z : ℂ) : ℝ := (1-‖w‖^2)/‖1+conj w*z‖^2

variable {w z : ℂ}

theorem phi_denom (hw : ‖w‖ < 1) (hz : ‖z‖ ≤ 1) : 1+conj w*z ≠ 0 := by
  have h : ‖conj w*z‖ < 1 := by
    rw [norm_mul, RCLike.norm_conj]
    exact (mul_le_of_le_one_right (norm_nonneg _) hz).trans_lt hw
  intro he
  rw [show conj w*z = -1 by linear_combination he, norm_neg, norm_one] at h
  exact lt_irrefl _ h

theorem phi_balance (hw : ‖w‖ < 1) (hz : ‖z‖ ≤ 1) :
    1-‖phi w z‖^2 = jac w z*(1-‖z‖^2) := by
  have hd := norm_ne_zero_iff.mpr (phi_denom hw hz)
  rw [phi, jac, norm_div, div_pow]
  field_simp
  rw [Complex.sq_norm (1+conj w*z), Complex.sq_norm (w+z), Complex.normSq_add,
    Complex.normSq_add, Complex.normSq_one, map_mul, Complex.normSq_conj, one_mul,
    map_mul, starRingEnd_self_apply, Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq]
  ring

theorem jac_pos (hw : ‖w‖ < 1) (hz : ‖z‖ ≤ 1) : 0 < jac w z := by
  exact div_pos (by nlinarith [norm_nonneg w]) (pow_pos (norm_pos_iff.mpr (phi_denom hw hz)) _)

theorem phi_disk (hw : ‖w‖ < 1) (hz : ‖z‖ ≤ 1) : ‖phi w z‖ ≤ 1 := by
  have h := mul_nonneg (jac_pos hw hz).le (show 0 ≤ 1-‖z‖^2 by nlinarith [norm_nonneg z])
  rw [← phi_balance hw hz] at h
  nlinarith

theorem phi_open (hw : ‖w‖ < 1) (hz : ‖z‖ < 1) : ‖phi w z‖ < 1 := by
  have h := mul_pos (jac_pos hw hz.le) (show 0 < 1-‖z‖^2 by nlinarith [norm_nonneg z])
  rw [← phi_balance hw hz.le] at h
  nlinarith

theorem phi_left (hw : ‖w‖ < 1) (hz : ‖z‖ ≤ 1) : phi (-w) (phi w z) = z := by
  have hd := phi_denom (show ‖-w‖ < 1 by rwa [norm_neg]) (phi_disk hw hz)
  rw [phi, div_eq_iff hd, map_neg, phi]
  have h := phi_denom hw hz
  field_simp
  ring

theorem phi_deriv (hw : ‖w‖ < 1) (hz : ‖z‖ ≤ 1) :
    HasDerivAt (phi w) ((1-conj w*w)/(1+conj w*z)^2) z := by
  have ha : HasDerivAt (fun x => w + x) 1 z := (hasDerivAt_id' z).const_add w
  have hb : HasDerivAt (fun x => 1 + conj w*x) (conj w) z := by
    simpa only [mul_one] using ((hasDerivAt_id' z).const_mul (conj w)).const_add 1
  convert ha.div hb (phi_denom hw hz) using 1
  ring

theorem phi_deriv_norm (hw : ‖w‖ < 1) (_hz : ‖z‖ ≤ 1) :
    ‖(1-conj w*w)/(1+conj w*z)^2‖ = jac w z := by
  have h : (1-conj w*w) = ((1-‖w‖^2 : ℝ) : ℂ) := by
    rw [Complex.conj_mul', Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_pow]
  rw [h, norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (by nlinarith [norm_nonneg w] : 0 ≤ 1-‖w‖^2)]
  rfl

#print axioms phi_denom
#print axioms phi_balance
#print axioms jac_pos
#print axioms phi_disk
#print axioms phi_open
#print axioms phi_left
#print axioms phi_deriv
#print axioms phi_deriv_norm
end Helson
