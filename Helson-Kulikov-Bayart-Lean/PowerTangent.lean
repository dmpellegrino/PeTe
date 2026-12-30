import PolynomialData

noncomputable section
namespace Helson
open MeasureTheory
open scoped ComplexConjugate

def powerDual (κ : ℝ) (a : ℂ) := conj (((‖a‖^(κ-2) : ℝ) : ℂ) * a)

theorem powerDual_norm {κ : ℝ} (hk : 1 < κ) (a : ℂ) :
    ‖powerDual κ a‖ = ‖a‖^(κ-1) := by
  rw [powerDual, RCLike.norm_conj, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),
    ← Real.rpow_add_one' (norm_nonneg _) (by linarith : κ-2+1 ≠ 0)]
  ring_nf

theorem powerDual_self {κ : ℝ} (hk : 1 < κ) (a : ℂ) :
    (powerDual κ a * a).re = ‖a‖^κ := by
  rw [powerDual, map_mul, Complex.conj_ofReal, mul_assoc, Complex.conj_mul',
    ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re, ← Real.rpow_two,
    ← Real.rpow_add' (norm_nonneg _) (by linarith : κ-2+2 ≠ 0)]
  ring_nf

theorem power_tangent {κ : ℝ} (hk : 1 < κ) (a b : ℂ) :
    κ * (powerDual κ a * b).re + (1-κ) * ‖a‖^κ ≤ ‖b‖^κ := by
  have hc := Real.HolderConjugate.conjExponent hk
  have h := (Complex.re_le_norm (powerDual κ a * b))
  rw [norm_mul, powerDual_norm hk] at h
  have hy := Real.young_inequality_of_nonneg (Real.rpow_nonneg (norm_nonneg a) (κ-1))
    (norm_nonneg b) hc.symm
  rw [← Real.rpow_mul (norm_nonneg _), hc.sub_one_mul_conj] at hy
  have ht := mul_le_mul_of_nonneg_left (h.trans hy) hc.nonneg
  rw [mul_add, mul_div_cancel₀ _ hc.ne_zero,
    show κ * (‖a‖^κ / Real.conjExponent κ) = (κ / Real.conjExponent κ) * ‖a‖^κ by ring,
    hc.div_conj_eq_sub_one] at ht
  linarith

/-- At every point, f has a harmonic minorant attaining its value. -/
def DiskSupports (f : ℂ → ℝ) : Prop :=
  ∀ z : ℂ, ‖z‖ ≤ 1 → ∃ A : ℂ → ℂ, DifferentiableOn ℂ A (Metric.closedBall 0 1) ∧
    (A z).re = f z ∧ ∀ x, ‖x‖ ≤ 1 → (A x).re ≤ f x

#print axioms powerDual_norm
#print axioms powerDual_self
#print axioms power_tangent
end Helson
