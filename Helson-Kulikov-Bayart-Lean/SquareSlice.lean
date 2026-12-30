import PolynomialData

noncomputable section
namespace Helson
open MeasureTheory MvPolynomial

theorem square_slice {n : ℕ} (p κ : ℝ) (P : MvPolynomial (Fin n) ℂ) (j : Fin n)
    {w : ℂ} (hw : ‖w‖ < 1) (z : ℂ) :
    (∫ y, ((jac w z)^(p/2) * ‖eval (Function.update y j (phi w z)) P‖^(κ/2))^2
      ∂bergmanLaw n p) = recentered p (polynomialMarginal p κ P j) w z := by
  have hpow {x : ℝ} (hx : 0 ≤ x) (r : ℝ) : (x^(r/2))^2 = x^r := by
    rw [← Real.rpow_mul_natCast hx]
    norm_num
  have hj : 0 ≤ jac w z :=
    div_nonneg (by nlinarith [norm_nonneg w]) (sq_nonneg _)
  simp_rw [mul_pow, hpow hj, hpow (norm_nonneg _)]
  rw [integral_const_mul]
  rfl

#print axioms square_slice
end Helson
