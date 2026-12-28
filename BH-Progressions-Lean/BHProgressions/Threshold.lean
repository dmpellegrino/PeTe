import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Finset.Max
import Mathlib.Tactic

/-! Scalar steps in the application of concentration in Theorems A and B(1)
of arXiv:2610.36887. -/

namespace BHProgressions.Threshold

/-- The logarithmic threshold ensures the required deficit estimate. -/
theorem log_threshold (N theta m : ℝ) (hN : 0 < N) (hTheta : 0 < theta)
    (hm : 0 < m) (h : Real.log N < m * Real.log (1 + theta)) :
    Real.rpow N (1 / m) - 1 < theta := by
  have h' : Real.log N / m < Real.log (1 + theta) :=
    (div_lt_iff₀ hm).2 (by simpa [mul_comm] using h)
  have hlog : Real.log N * (1 / m) < Real.log (1 + theta) := by
    simpa [div_eq_mul_inv] using h'
  have hExp := Real.exp_lt_exp.mpr hlog
  rw [Real.exp_log (show 0 < 1 + theta by linarith)] at hExp
  change N ^ (1/m : ℝ) - 1 < theta
  rw [Real.rpow_def_of_pos hN]
  linarith

/-- Strict monotonicity transfers a small deficit to a strict tail bound. -/
theorem tail_below_threshold (C delta theta exponent tau kappa : ℝ)
    (hC : 0 < C) (hDelta : 0 ≤ delta) (hSmall : delta < theta)
    (hExp : 0 < exponent) (hTau : tau ≤ C * Real.rpow delta exponent)
    (hTheta : C * Real.rpow theta exponent = kappa) : tau < kappa := by
  have hp : Real.rpow delta exponent < Real.rpow theta exponent :=
    Real.rpow_lt_rpow hDelta hSmall hExp
  calc
    tau ≤ C * Real.rpow delta exponent := hTau
    _ < C * Real.rpow theta exponent := mul_lt_mul_of_pos_left hp hC
    _ = kappa := hTheta

/-- The largest coefficient strictly exceeds K times any remaining
coefficient when the normalized squared mass of the tail is small. -/
theorem coefficient_separation (a b tau K : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hK : 0 ≤ K)
    (haSq : a^2 = 1 - tau) (hbSq : b^2 ≤ tau)
    (htau : tau < 1 / (K^2 + 1)) : K * b < a := by
  have hDen : 0 < K^2 + 1 := by positivity
  have h1 : tau * (K^2 + 1) < 1 := (lt_div_iff₀ hDen).1 htau
  have h2 : K^2 * b^2 ≤ K^2 * tau :=
    mul_le_mul_of_nonneg_left hbSq (sq_nonneg K)
  have hSq : (K*b)^2 < a^2 := by nlinarith
  by_contra! hn
  have hKb : 0 ≤ K*b := mul_nonneg hK hb
  have hh := mul_nonneg (sub_nonneg.mpr hn) (show 0 ≤ K*b+a by linarith)
  nlinarith

end BHProgressions.Threshold

#print axioms BHProgressions.Threshold.log_threshold
#print axioms BHProgressions.Threshold.tail_below_threshold
#print axioms BHProgressions.Threshold.coefficient_separation
