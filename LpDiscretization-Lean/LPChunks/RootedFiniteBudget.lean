import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

open scoped BigOperators

namespace PTHeight

set_option maxHeartbeats 200000

/-- The finite sum budget for the disjoint union of band and exact tests. -/
theorem rooted_finite_threshold_budget {B C : Type*} [Fintype B] [Fintype C]
    (M : ℕ) (lam : B → ℝ)
    (hb : (∑ b, Real.exp (-(lam b)^2/16)) ≤ (M:ℝ)/64)
    (hc : (Fintype.card C:ℝ) ≤ (M:ℝ)/64) :
    (∑' j : B ⊕ C, Real.exp (-(Sum.elim lam (fun _ : C => (0:ℝ)) j)^2/16)) ≤
      (M:ℝ)/16 := by
  classical
  let f : B ⊕ C → ℝ := fun j =>
    Real.exp (-(Sum.elim lam (fun _ : C => (0:ℝ)) j)^2/16)
  change (∑' j, f j) ≤ (M:ℝ)/16
  have hsplit : (∑ j, f j) =
      (∑ b : B, f (Sum.inl b)) + (∑ c : C, f (Sum.inr c)) :=
    Fintype.sum_sum_type f
  have hleft : (∑ b : B, f (Sum.inl b)) ≤ (M:ℝ)/64 := hb
  have hzero : Real.exp (-(0:ℝ)^2/16) = 1 := by
    rw [zero_pow (by decide : (2:ℕ) ≠ 0), neg_zero, zero_div, Real.exp_zero]
  have hright : (∑ c : C, f (Sum.inr c)) = (Fintype.card C:ℝ) := by
    change (∑ _c : C, Real.exp (-(0:ℝ)^2/16)) = _
    simp only [hzero, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  have hM : 0 ≤ (M:ℝ) := Nat.cast_nonneg M
  calc
    (∑' j, f j) = ∑ j, f j := tsum_fintype f
    _ = (∑ b : B, f (Sum.inl b)) + (∑ c : C, f (Sum.inr c)) := hsplit
    _ ≤ (M:ℝ)/64 + (M:ℝ)/64 :=
      add_le_add hleft (hright.trans_le hc)
    _ ≤ (M:ℝ)/16 := by linarith only [hM]

#print axioms rooted_finite_threshold_budget

end PTHeight

