import RosWeightedMaclaurin
import Mathlib.Analysis.SpecialFunctions.Exp
open Finset
namespace RosWeighted
noncomputable section

theorem exp_quadratic (x : ℝ) (hx : |x| ≤ 1) :
    Real.exp x ≤ 1 + x + x^2 := by
  have hz : ‖(x : ℂ)‖ ≤ 1 := by simpa using hx
  have h := Complex.norm_exp_sub_one_sub_id_le hz
  have h' : |Real.exp x - 1 - x| ≤ |x|^2 := by
    simpa only [← Complex.ofReal_exp, ← Complex.ofReal_one, ← Complex.ofReal_sub,
      Complex.norm_real, Real.norm_eq_abs] using h
  have hh := (le_abs_self (Real.exp x - 1 - x)).trans h'
  rw [sq_abs] at hh
  linarith

theorem phase_mgf_two (x : ℝ) (hx : |x| ≤ 1) :
    (Real.exp x + Real.exp (-x))/2 ≤ 1 + x^2 := by
  have h := exp_quadratic x hx
  have h' := exp_quadratic (-x) (by simpa using hx)
  nlinarith

theorem phase_mgf_four (x y : ℝ) (hx : |x| ≤ 1) (hy : |y| ≤ 1) :
    (Real.exp x + Real.exp (-x) + Real.exp y + Real.exp (-y))/4 ≤
      1 + x^2 + y^2 := by
  have h := phase_mgf_two x hx
  have h' := phase_mgf_two y hy
  nlinarith [sq_nonneg x,sq_nonneg y]

variable {X : Type} [Fintype X] [DecidableEq X] [Nonempty X]

theorem permutation_mgf_majorant (S : Finset X) (v : X → ℝ)
    (hv : ∀ x, 0 ≤ v x) (lambda0 : ℝ) (hlambda : 0 ≤ lambda0) :
    (∑ σ : Equiv.Perm X, ∏ i ∈ S, (1 + lambda0 * v (σ i))) /
      (Fintype.card (Equiv.Perm X):ℝ) ≤
      Real.exp (S.card * (lambda0 * ((∑ x, v x)/(Fintype.card X:ℝ)))) := by
  classical
  have h := permutation_maclaurin S (fun x => 1 + lambda0 * v x)
    (fun x => add_nonneg zero_le_one (mul_nonneg hlambda (hv x)))
  have hc : (0:ℝ) < Fintype.card X := by exact_mod_cast Fintype.card_pos
  have hm : (∑ x : X, (1 + lambda0 * v x))/(Fintype.card X:ℝ) =
      1 + lambda0 * ((∑ x : X, v x)/(Fintype.card X:ℝ)) := by
    rw [sum_add_distrib, ← mul_sum]
    simp only [sum_const, card_univ, nsmul_eq_mul, mul_one]
    field_simp
  rw [hm] at h
  refine h.trans ?_
  rw [Real.exp_nat_mul]
  apply pow_le_pow_left₀
  · exact add_nonneg zero_le_one (mul_nonneg hlambda (div_nonneg (sum_nonneg fun x _ => hv x) (le_of_lt hc)))
  · linarith [Real.add_one_le_exp (lambda0 * ((∑ x : X, v x)/(Fintype.card X:ℝ)))]

#print axioms exp_quadratic
#print axioms phase_mgf_four
#print axioms permutation_mgf_majorant
end
end RosWeighted
