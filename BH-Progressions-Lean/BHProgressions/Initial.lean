import Mathlib.Algebra.Group.AddChar
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-! Initial lemmas for Pellegrino–Teixeira, arXiv:2610.36887.
The local manuscript is Rigidity_Exact_Complex_Polynomial_BH_POLISHED_RED.tex.
These are ingredients of the progression witness and concentration argument;
they are not a formalization of the complete Theorem A or B. -/

namespace BHProgressions

/-- The midpoint equation characterizes a nontrivial three-term progression. -/
theorem midpoint_iff {G : Type*} [AddCommGroup G] (a c b : G) :
    (∃ d : G, d ≠ 0 ∧ a = c - d ∧ b = c + d) ↔
      a ≠ c ∧ a + b = c + c := by
  constructor
  · rintro ⟨d, hd, ha, hb⟩
    constructor
    · intro h
      have h' : c - d = c := ha.symm.trans h
      apply hd
      calc
        d = c - (c - d) := by abel
        _ = c - c := by rw [h']
        _ = 0 := sub_self c
    · rw [ha, hb]
      abel
  · rintro ⟨hne, hmid⟩
    refine ⟨c - a, ?_, ?_, ?_⟩
    · intro h
      exact hne (sub_eq_zero.mp h).symm
    · abel
    · calc
        b = (a + b) - a := by abel
        _ = (c + c) - a := by rw [hmid]
        _ = c + (c - a) := by abel

/-- Squared modulus of the reduced progression witness
1 + εw - εw⁻¹, written in real coordinates of w on the unit circle. -/
theorem witness_sq_bound (e x y : ℝ) (h : x^2 + y^2 = 1) :
    (1 + e*x - e*x)^2 + (e*y + e*y)^2 ≤ 1 + 4*e^2 := by
  have hy : y^2 ≤ 1 := by nlinarith [sq_nonneg x]
  have hmul := mul_nonneg (sq_nonneg e) (sub_nonneg.mpr hy)
  nlinarith

/-- The bound is attained for w = i. -/
theorem witness_sq_attained (e : ℝ) :
    (1 + e*0 - e*0)^2 + (e*1 + e*1)^2 = 1 + 4*e^2 := by
  ring

/-- The scalar expression for the witness ratio is strictly greater than one.
The separate bridge from this expression to the polynomial norm is pending. -/
theorem witness_ratio_gt_one (m : ℕ) (hm : 0 < m) :
    1 < Real.rpow (1 + Real.rpow 2 (1 - (m : ℝ))) (1 / (2 * (m : ℝ))) := by
  have hmR : 0 < (m : ℝ) := by exact_mod_cast hm
  have hpow : 0 < Real.rpow 2 (1 - (m : ℝ)) :=
    Real.rpow_pos_of_pos (by norm_num) _
  apply Real.one_lt_rpow
  · linarith
  · positivity

/-- Scalar step in the uniqueness of the largest coefficient:
normalized squared mass outside the chosen coefficient is less than 1/2. -/
theorem concentrated_sq_strict (a b tau : ℝ)
    (ha : a^2 = 1 - tau) (hb : b^2 ≤ tau) (htau : tau < 1/2) :
    b^2 < a^2 := by
  linarith

end BHProgressions

#print axioms BHProgressions.midpoint_iff
#print axioms BHProgressions.witness_sq_bound
#print axioms BHProgressions.witness_sq_attained
#print axioms BHProgressions.witness_ratio_gt_one
#print axioms BHProgressions.concentrated_sq_strict
