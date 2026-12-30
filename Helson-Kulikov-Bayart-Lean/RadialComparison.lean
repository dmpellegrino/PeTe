import SpinSemigroup
import RadialDecay
import RadialCorrelation
import IntegralSupport

noncomputable section
namespace Helson
open MeasureTheory MvPolynomial

variable {n : ℕ} {p s κ : ℝ}

/-- The estimate with the half time on the left is stronger than needed. -/
theorem radial_half_bound (hp : 1 < p) (hs : 0 < s) (hk : 1 < κ)
    (P : MvPolynomial (Fin n) ℂ) :
    (∫ y, ‖radialEval P s y‖^κ ∂bergmanLaw n p) ≤
      heatOverlap p (polynomialDensity κ P) (s+s) := by
  let f := fun y => ‖eval y P‖^(κ/2)
  have ha : 0 < κ/2 := by linarith
  have cf : Continuous f := P.continuous_eval.norm.rpow_const (fun _ => Or.inr ha.le)
  have hv (y : Fin n → ℂ) : ‖radialEval P s y‖^κ ≤ (angleAvg s f y)^2 := by
    have h := pow_le_pow_left₀ (Real.rpow_nonneg (norm_nonneg _) _)
      (poisson_submean hs ha P y) 2
    rw [← Real.rpow_mul_natCast (norm_nonneg _)] at h
    norm_num at h
    exact h
  have hi : Integrable (fun y => (angleAvg s f y)^2) (bergmanLaw n p) :=
    joint_cont_integrable hp ((angleAvg_cont hs cf).pow 2)
  have h := integral_mono (radial_integrable hp hk P s) hi hv
  rw [avg_square hp hs cf] at h
  have he (y : Fin n → ℂ) : Real.sqrt (polynomialDensity κ P y) = f y := by
    rw [polynomialDensity, Real.sqrt_eq_rpow, ← Real.rpow_mul (norm_nonneg _),
      show κ * (1/2) = κ/2 by ring]
  unfold heatOverlap overlap
  simp only [Function.comp_apply, he]
  exact h

theorem radial_comparison (hp : 1 < p) (hs : 0 < s) (hk : 1 < κ)
    (P : MvPolynomial (Fin n) ℂ) :
    (∫ y, ‖radialEval P s y‖^κ ∂bergmanLaw n p) ≤
      heatOverlap p (polynomialDensity κ P) s := by
  have ht : 0 < s/2 := half_pos hs
  have h := (half_decay hp ht hk P).trans (radial_half_bound hp ht hk P)
  rwa [add_halves] at h

#print axioms radial_half_bound
#print axioms radial_comparison
end Helson
