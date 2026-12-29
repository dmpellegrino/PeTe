import MaximalD
import LevyD
namespace TypicalBH
open MeasureTheory Real Radial Finset
variable {m n : ℕ}
theorem reflectBoundD (S : Finset (Fin n)) (w : IdxD m n → ℝ) (t : ℝ) (i : Fin n) :
    (gaussian (VecD m n)).real {a | ∃ j, j ≤ m ∧ a ∈ overD S (cutD w i j) t} ≤
      2*(gaussian (VecD m n)).real (overD S w t) := by
  refine levyD m (fun j => overD S (cutD w i j) t) (overD S w t)
    (fun _ => overMeasD _ _ _) (overMeasD _ _ _) (reflectD i)
    (fun j => flipD (fun α : IdxD m n => if α.val i ≤ j then 1 else -1)
      (by intro α; split <;> norm_num)) (invariantD S w i t) ?_
  rintro j _ a ⟨x,hx⟩
  let L := fun b : VecD m n => ∑ α, b α * w α * ∏ l ∈ S, (x l).val ^ α.val l
  have eq : L a + L (reflectD i j a) =
      2*(∑ α, a α * cutD w i j α * ∏ l ∈ S, (x l).val ^ α.val l) := by
    unfold L
    rw [← sum_add_distrib,mul_sum]
    apply sum_congr rfl
    intro α _
    by_cases h : α.val i ≤ j <;> simp [reflectD,cutD,h] <;> ring
  by_cases ha : t < |L a|
  · exact Or.inl ⟨x,ha⟩
  refine Or.inr ⟨x,?_⟩
  change t < |L (reflectD i j a)|
  have h := abs_add_le (L a) (L (reflectD i j a))
  rw [eq,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)] at h
  linarith
#print axioms reflectBoundD
end TypicalBH
