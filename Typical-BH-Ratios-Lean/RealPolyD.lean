import NumeratorD
namespace TypicalBH
open Finset
noncomputable section
abbrev CubeD (n : ℕ) := Fin n → Set.Icc (-1 : ℝ) 1

def realPolyD {m n : ℕ} (a : VecD m n) (x : CubeD n) : ℝ :=
  ∑ α : ↥(full m n), a α * ∏ j, (x j).val ^ α.val j

def realSupD {m n : ℕ} (a : VecD m n) : ℝ :=
  ⨆ x : CubeD n, |realPolyD a x|

lemma evalBoundD {m n : ℕ} (a : VecD m n) (x : CubeD n) :
    |realPolyD a x| ≤ realSupD a := by
  have h : Continuous (realPolyD a) := by unfold realPolyD; fun_prop
  exact le_ciSup (isCompact_range h.abs).bddAbove x

theorem blockBoundD {m n : ℕ} (a : VecD m n) (i : Fin n) (b : Bool) :
    |∑ α : ↥(full m n), if decide (Even (α.val i)) = b then a α else 0| ≤ realSupD a := by
  let x : CubeD n := fun _ => ⟨1, by norm_num⟩
  let y : CubeD n := fun j => ⟨if j = i then -1 else 1, by split <;> norm_num⟩
  let c : ℝ := if b then 1 else -1
  have hy (α : ↥(full m n)) :
      (∏ j, (y j).val ^ α.val j) = (-1:ℝ)^α.val i := by
    rw [prod_eq_single i]
    · simp [y]
    · intro j _ hj; simp [y, hj]
    · simp
  have eq : (∑ α : ↥(full m n), if decide (Even (α.val i)) = b then a α else 0) =
      (realPolyD a x + c * realPolyD a y) / 2 := by
    unfold realPolyD
    rw [mul_sum, ← sum_add_distrib, sum_div]
    apply sum_congr rfl
    intro α _
    rw [hy, neg_one_pow_eq_ite]
    cases b <;> by_cases h : Even (α.val i) <;> simp [h, c, x]
  have hc : |c| = 1 := by cases b <;> simp [c]
  rw [eq, abs_div, abs_of_pos (by norm_num : (0:ℝ) < 2), div_le_iff₀ (by norm_num)]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, hc, one_mul]
  linarith [evalBoundD a x, evalBoundD a y]

#print axioms blockBoundD
end
end TypicalBH
