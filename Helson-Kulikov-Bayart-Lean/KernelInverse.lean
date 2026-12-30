import MarginalRemainder
noncomputable section
namespace Helson
open scoped ComplexConjugate

theorem kernel_branch {D : ℂ} {c : ℝ} (hD : 0 < D.re) (hc : 0 < c) (a : ℝ) :
    (D^2/(c:ℂ))^(a:ℂ) * (((c^a : ℝ) : ℂ) * D^((-(2*a) : ℝ) : ℂ)) = 1 := by
  have hd : D ≠ 0 := by intro h; simp [h] at hD
  have hn := Complex.ofReal_ne_zero.mpr hc.ne'
  have ha := abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hD))
  have hs : Complex.log (D^2) = Complex.log D + Complex.log D := by
    have he : Complex.exp (Complex.log D + Complex.log D) = D^2 := by
      rw [Complex.exp_add,Complex.exp_log hd,sq]
    rw [← he,Complex.log_exp]
    · rw [Complex.add_im,Complex.log_im]
      linarith
    · rw [Complex.add_im,Complex.log_im]
      linarith
  have hl : Complex.log (D^2/(c:ℂ)) = -Complex.log c + (Complex.log D + Complex.log D) := by
    rw [div_eq_mul_inv,← Complex.ofReal_inv,Complex.log_mul_ofReal _ (inv_pos.mpr hc) _
      (pow_ne_zero 2 hd),Real.log_inv,Complex.ofReal_neg,Complex.ofReal_log hc.le,hs]
  rw [Complex.ofReal_cpow hc.le,Complex.cpow_def_of_ne_zero (div_ne_zero (pow_ne_zero 2 hd) hn),
    Complex.cpow_def_of_ne_zero hn,Complex.cpow_def_of_ne_zero hd,hl,
    ← Complex.exp_add,← Complex.exp_add,Complex.ofReal_neg,Complex.ofReal_mul,Complex.ofReal_ofNat]
  convert Complex.exp_zero using 2
  ring

theorem kernel_mazur_product (κ : ℝ) (z u : ℂ) : mazur κ z * mazur κ u = mazur κ (z*u) := by
  unfold mazur mazurFactor
  rw [norm_mul,Real.mul_rpow (norm_nonneg _) (norm_nonneg _),Complex.ofReal_mul]
  ring

theorem kernel_inverse (p κ : ℝ) {w x : ℂ} (hw : ‖w‖ < 1) (hx : ‖x‖ ≤ 1) :
    rawKernel p κ w (phi w x) * mazur κ (sliceFactor p κ w x) = 1 := by
  let D := 1+conj w*x
  let c := 1-‖w‖^2
  have hc : 0 < c := by unfold c; nlinarith [norm_nonneg w]
  have hd : D ≠ 0 := phi_denom hw hx
  have hu : 0 < D.re := by
    have hm : ‖conj w*x‖ < 1 := by
      rw [norm_mul,Complex.norm_conj]
      exact (mul_le_of_le_one_right (norm_nonneg _) hx).trans_lt hw
    unfold D
    rw [Complex.add_re,Complex.one_re]
    linarith [neg_le_abs (conj w*x).re, Complex.abs_re_le_norm (conj w*x)]
  have he : 1+conj (-w)*phi w x = (c:ℂ)/D := by
    have h : (1-conj w*w) = (c:ℂ) := by
      unfold c
      rw [Complex.conj_mul',Complex.ofReal_sub,Complex.ofReal_one,Complex.ofReal_pow]
    rw [← h,map_neg,phi]
    change 1 + -conj w * ((w+x)/D) = _
    field_simp
    unfold D
    ring
  have hr : (c:ℂ)/((c:ℂ)/D)^2 = D^2/(c:ℂ) := by
    have hn := Complex.ofReal_ne_zero.mpr hc.ne'
    field_simp
    ring
  rw [rawKernel,kernel_mazur_product,he,hr,sliceFactor,kernel_branch hu hc]
  simp [mazur,mazurFactor]

#print axioms kernel_inverse
end Helson
