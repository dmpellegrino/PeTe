import MarginalRemainder
noncomputable section
namespace Helson
open MeasureTheory Real MvPolynomial
variable {p κ : ℝ} {n : ℕ}

theorem mazur_product (κ : ℝ) (a b : ℂ) :
    mazur κ (a*b) = mazur κ a * mazur κ b := by
  unfold mazur mazurFactor
  rw [norm_mul,Real.mul_rpow (norm_nonneg a) (norm_nonneg b),Complex.ofReal_mul]
  ring

def sliceSquare (p κ : ℝ) (P : MvPolynomial (Fin n) ℂ) (i : Fin n) (w x : ℂ) :=
  ∫ y, ‖mazur κ (analyticSlice p κ P i w x y) -
    mazur κ (analyticSlice p κ P i w 0 y)‖^2 ∂bergmanLaw n p

theorem slice_transport (hp : 1 < p) (hk : 1 < κ) (P : MvPolynomial (Fin n) ℂ)
    (i : Fin n) {w : ℂ} (hw : ‖w‖ < 1)
    (hinv : ∀ x : ℂ, ‖x‖ ≤ 1 →
      rawKernel p κ w (phi w x) * mazur κ (sliceFactor p κ w x) = 1)
    (W : ℂ → ℝ) :
    (∫ z, W z * (∫ y, ‖mazur κ (eval (Function.update y i z) P) -
       rawKernel p κ w z * mazur κ (analyticSlice p κ P i w 0 y)‖^2 ∂bergmanLaw n p)
       ∂bergman p) =
    ∫ x, W (phi w x) * sliceSquare p κ P i w x ∂bergman p := by
  rw [phi_bergman hp hw]
  apply integral_congr_ae
  filter_upwards [disk_interior hp] with x hx
  rw [smul_eq_mul,mul_left_comm,← integral_const_mul]
  apply congrArg (fun t => W (phi w x)*t)
  apply integral_congr_ae
  filter_upwards with y
  have he : mazur κ (eval (Function.update y i (phi w x)) P) =
      rawKernel p κ w (phi w x)*mazur κ (analyticSlice p κ P i w x y) := by
    rw [analyticSlice,mazur_product,← mul_assoc,hinv x hx.le,one_mul]
  rw [he,← mul_sub,norm_mul,mul_pow,raw_kernel_sq p hk hw,← mul_assoc,
    kernel_cancel p hw hx,one_mul]

#print axioms slice_transport
end Helson
