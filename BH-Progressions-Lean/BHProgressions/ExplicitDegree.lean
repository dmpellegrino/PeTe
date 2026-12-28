import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Finset.Max
import Mathlib.Tactic

/-! Exact scalar threshold used in Theorems A and B. -/
namespace BHProgressions.ExplicitDegree

/-- The power in the degree cutoff is reciprocal to the iterated-square-root
exponent in the concentration estimate. -/
theorem reciprocal_powers (k : ℕ) :
    (((2 : ℕ)^k : ℕ) : ℝ) * ((1/2 : ℝ)^k) = 1 := by
  push_cast
  rw [← mul_pow]
  norm_num

/-- The specific threshold makes the concentration bound equal kappa. -/
theorem cutoff_identity (C kappa : ℝ) (k : ℕ)
    (hC : 0 < C) (hk : 0 < kappa) :
    C * Real.rpow ((kappa/C)^((2:ℕ)^k)) ((1/2:ℝ)^k) = kappa := by
  have hx : 0 ≤ kappa/C := div_nonneg hk.le hC.le
  have hroot : ((kappa/C)^((2:ℕ)^k)) ^ ((1/2:ℝ)^k) = kappa/C := by
    calc
      _ = ((kappa/C)^((((2:ℕ)^k : ℕ) : ℝ))) ^ ((1/2:ℝ)^k) := by
        rw [Real.rpow_natCast]
      _ = (kappa/C) ^ ((((2:ℕ)^k : ℕ) : ℝ) * ((1/2:ℝ)^k)) :=
        (Real.rpow_mul hx _ _).symm
      _ = kappa/C := by rw [reciprocal_powers, Real.rpow_one]
  change C * (((kappa/C)^((2:ℕ)^k)) ^ ((1/2:ℝ)^k)) = kappa
  rw [hroot]
  field_simp [ne_of_gt hC]

/-- The logarithmic ratio is strictly below any integer larger than its ceiling. -/
theorem ceiling_cutoff (N theta : ℝ) (m : ℤ)
    (hTheta : 0 < theta)
    (hm : Int.ceil (Real.log N / Real.log (1+theta)) + 1 ≤ m) :
    Real.log N < (m : ℝ) * Real.log (1+theta) := by
  let q := Real.log N / Real.log (1+theta)
  have hq : q ≤ (Int.ceil q : ℝ) := Int.le_ceil q
  have hmR : (Int.ceil q : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast hm
  have hlt : q < (m : ℝ) := by linarith
  have hd : 0 < Real.log (1+theta) := Real.log_pos (by linarith)
  exact (div_lt_iff₀ hd).1 hlt

/-- The concentration threshold is strictly smaller than one half
when N≥3, exactly as required in the uniqueness argument. -/
theorem kappa_lt_half (N : ℝ) (hN : 3 ≤ N) :
    1 / (16*(N-1)^3+1) < 1/2 := by
  have hpow : (2:ℝ)^3 ≤ (N-1)^3 :=
    pow_le_pow_left₀ (by norm_num) (by linarith) 3
  have hd : 0 < 16*(N-1)^3+1 := by positivity
  apply (div_lt_div_iff₀ hd (by norm_num : (0:ℝ)<2)).2
  nlinarith

end BHProgressions.ExplicitDegree
#print axioms BHProgressions.ExplicitDegree.reciprocal_powers
#print axioms BHProgressions.ExplicitDegree.cutoff_identity
#print axioms BHProgressions.ExplicitDegree.ceiling_cutoff
#print axioms BHProgressions.ExplicitDegree.kappa_lt_half
