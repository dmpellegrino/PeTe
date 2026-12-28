import FarmerJohnson.IntegralGraphCotypeSpace
import Mathlib.Analysis.Normed.Lp.lpSpace
open scoped BigOperators ENNReal
namespace FarmerJohnson.IntegralBlock
open Rademacher
noncomputable section
variable {n : ℕ}

theorem sign_mean_sq_le_mean_sq (a : (Fin n → Bool) → ℝ) :
    (((2:ℝ)^n)⁻¹ * ∑ r, a r)^2 ≤ ((2:ℝ)^n)⁻¹ * ∑ r, (a r)^2 := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq (R := ℝ) Finset.univ
    (fun _ : Fin n → Bool => 1) a
  simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one,
    Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
    Nat.cast_pow, Nat.cast_ofNat] at h
  have hn : (2:ℝ)^n ≠ 0 := by positivity
  calc
    _ = (((2:ℝ)^n)⁻¹)^2 * (∑ r, a r)^2 := by ring
    _ ≤ (((2:ℝ)^n)⁻¹)^2 * ((2:ℝ)^n * ∑ r, (a r)^2) :=
      mul_le_mul_of_nonneg_left h (sq_nonneg _)
    _ = _ := by field_simp; ring

theorem cotype_second_of_first {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (C : ℝ) (x : Fin n → E)
    (h : Real.sqrt (∑ i, ‖x i‖^2) ≤ C * (((2:ℝ)^n)⁻¹ *
      ∑ r : Fin n → Bool, ‖∑ i, sign (r i) • x i‖)) :
    ∑ i, ‖x i‖^2 ≤ C^2 * (((2:ℝ)^n)⁻¹ *
      ∑ r : Fin n → Bool, ‖∑ i, sign (r i) • x i‖^2) := by
  let a (r : Fin n → Bool) := ‖∑ i, sign (r i) • x i‖
  have hh := pow_le_pow_left₀ (Real.sqrt_nonneg _) h 2
  rw [Real.sq_sqrt (by positivity), mul_pow] at hh
  exact hh.trans (mul_le_mul_of_nonneg_left (sign_mean_sq_le_mean_sq a) (sq_nonneg _))

variable {J : Type*} {E : J → Type*} [∀ j, NormedAddCommGroup (E j)]
    [∀ j, NormedSpace ℝ (E j)]

theorem lp_two_cotype_sum (C : ℝ) (x : Fin n → lp E 2)
    (h : ∀ j, (∑ i, ‖x i j‖^2) ≤ C^2 * (((2:ℝ)^n)⁻¹ *
      ∑ r : Fin n → Bool, ‖∑ i, sign (r i) • x i j‖^2)) :
    ∑ i, ‖x i‖^2 ≤ C^2 * (((2:ℝ)^n)⁻¹ *
      ∑ r : Fin n → Bool, ‖∑ i, sign (r i) • x i‖^2) := by
  have hp (y : lp E 2) : HasSum (fun j => ‖y j‖^2) (‖y‖^2) := by
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
      lp.hasSum_norm (show 0 < (2:ENNReal).toReal by norm_num) y
  let z (r : Fin n → Bool) : lp E 2 := ∑ i, sign (r i) • x i
  have hz (r : Fin n → Bool) (j : J) : z r j = ∑ i, sign (r i) • x i j := by
    unfold z
    rw [lp.coeFn_sum]
    simp [Finset.sum_apply, lp.coeFn_smul]
  have hl : HasSum (fun j => ∑ i, ‖x i j‖^2) (∑ i, ‖x i‖^2) :=
    hasSum_sum (s := Finset.univ) (fun i _ => hp (x i))
  have hr : HasSum (fun j => ∑ r, ‖z r j‖^2) (∑ r, ‖z r‖^2) :=
    hasSum_sum (s := Finset.univ) (fun r _ => hp (z r))
  have hr' := hr.mul_left (C^2 * ((2:ℝ)^n)⁻¹)
  have hle (j : J) : (∑ i, ‖x i j‖^2) ≤
      (C^2 * ((2:ℝ)^n)⁻¹) * ∑ r, ‖z r j‖^2 := by
    simp_rw [hz]
    rw [mul_assoc]
    exact h j
  have hh := Summable.tsum_le_tsum hle hl.summable hr'.summable
  rw [hl.tsum_eq, hr'.tsum_eq, mul_assoc] at hh
  exact hh

end
end FarmerJohnson.IntegralBlock
#print axioms FarmerJohnson.IntegralBlock.sign_mean_sq_le_mean_sq
#print axioms FarmerJohnson.IntegralBlock.cotype_second_of_first
#print axioms FarmerJohnson.IntegralBlock.lp_two_cotype_sum
