import NumeratorD
namespace TypicalBH
open Real
noncomputable section
variable {m n : ℕ}
def signVecD (m : ℕ) (i : Fin n) (b : Bool) : VecD m n :=
  WithLp.toLp 2 (fun α => if decide (Even (α.val i)) = b then 1 else 0)

lemma signInnerD (i : Fin n) (b : Bool) (a : VecD m n) :
    inner ℝ (signVecD m i b) a =
    ∑ α : ↥(full m n), if decide (Even (α.val i)) = b then a α else 0 := by
  rw [PiLp.inner_apply]
  apply Finset.sum_congr rfl
  intro α _
  simp [signVecD]

lemma signOrthD (m : ℕ) (i : Fin n) :
    inner ℝ (signVecD m i true) (signVecD m i false) = 0 := by
  rw [signInnerD]
  apply Finset.sum_eq_zero
  intro α _
  by_cases h : Even (α.val i) <;> simp [signVecD,h]

lemma signNormD (m : ℕ) (i : Fin n) (b : Bool) :
    ‖signVecD m i b‖^2 =
    (((full m n).filter (fun α => decide (Even (α i)) = b)).card:ℝ) := by
  rw [← real_inner_self_eq_norm_sq, signInnerD]
  trans ∑ α ∈ full m n, if decide (Even (α i)) = b then (1:ℝ) else 0
  · conv_rhs => rw [← Finset.sum_attach]
    apply Finset.sum_congr rfl
    intro α _
    by_cases h : decide (Even (α.val i)) = b <;> simp only [signVecD, WithLp.ofLp_toLp,h,if_true,if_false]
  · simp
#print axioms signInnerD
#print axioms signOrthD
#print axioms signNormD
end
end TypicalBH
