import FarmerJohnson.IntegralBlockUpper
open scoped BigOperators
namespace FarmerJohnson.IntegralBlock
open Rademacher IntegralSigns
noncomputable section
variable {J : Type*} [Fintype J] [DecidableEq J]

theorem abs_pair_sum (a b : ℝ) : |a|+|b| ≤ |a-b|+|a+b| := by
  by_cases ha : 0 ≤ a <;> by_cases hb : 0 ≤ b
  · rw [abs_of_nonneg ha, abs_of_nonneg hb, abs_of_nonneg (add_nonneg ha hb)]
    linarith [abs_nonneg (a-b)]
  · rw [abs_of_nonneg ha, abs_of_nonpos (le_of_not_ge hb),
        abs_of_nonneg (sub_nonneg.mpr (by linarith : b ≤ a))]
    linarith [abs_nonneg (a+b)]
  · rw [abs_of_nonpos (le_of_not_ge ha), abs_of_nonneg hb,
        abs_of_nonpos (sub_nonpos.mpr (by linarith : a ≤ b))]
    linarith [abs_nonneg (a+b)]
  · rw [abs_of_nonpos (le_of_not_ge ha), abs_of_nonpos (le_of_not_ge hb),
        abs_of_nonpos (add_nonpos (le_of_not_ge ha) (le_of_not_ge hb))]
    linarith [abs_nonneg (a-b)]

def signMean (f : (J → Bool) → ℝ) : ℝ :=
  (Fintype.card (J → Bool):ℝ)⁻¹ * ∑ r, f r

theorem signMean_same (j : J) (a b : ℝ) :
    signMean (fun r => |sign (r j)*a-sign (r j)*b|) = |a-b| := by
  have hpos := card_sign_pos (S:=J)
  simp_rw [← mul_sub, abs_mul, sign_abs, one_mul]
  unfold signMean
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp

theorem signMean_cross (j k : J) (hjk : j ≠ k) (a b : ℝ) :
    (|a|+|b|)/2 ≤ signMean (fun r => |sign (r j)*a-sign (r k)*b|) := by
  let f (r : J → Bool) := |sign (r j)*a-sign (r k)*b|
  have hp (r : J → Bool) : |a|+|b| ≤ f r + f (flip j r) := by
    unfold f
    rw [flip_at, flip_other (Ne.symm hjk), sign_not]
    have h := abs_pair_sum (sign (r j)*a) (sign (r k)*b)
    rw [abs_mul, abs_mul, sign_abs, sign_abs, one_mul, one_mul] at h
    convert h using 1
    congr 1
    rw [neg_mul, show -(sign (r j)*a) - sign (r k)*b = -(sign (r j)*a + sign (r k)*b) by ring, abs_neg]
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun r _ => hp r)
  simp only [Finset.sum_add_distrib] at hs
  rw [Equiv.sum_comp (flip j) f] at hs
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hs
  have hpos := card_sign_pos (S:=J)
  unfold signMean
  change (|a|+|b|)/2 ≤ (Fintype.card (J→Bool):ℝ)⁻¹ * ∑ r,f r
  rw [← div_eq_inv_mul, le_div_iff₀ hpos]
  linarith
end
end FarmerJohnson.IntegralBlock
#print axioms FarmerJohnson.IntegralBlock.abs_pair_sum
#print axioms FarmerJohnson.IntegralBlock.signMean_same
#print axioms FarmerJohnson.IntegralBlock.signMean_cross
