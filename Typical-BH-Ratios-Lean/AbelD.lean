import RealPolyD
namespace TypicalBH
open Finset Real

theorem abelD {ι : Type} [Fintype ι] (a : ι → ℝ) (k : ι → ℕ) (m : ℕ)
    (hk : ∀ i, k i ≤ m) {x : ℝ} (hx : |x| ≤ 1) {B : ℝ}
    (h : ∀ (s : ℝ), |s| = 1 → ∀ j : ℕ, j ≤ m →
      |∑ i, if k i ≤ j then a i * s^(k i) else 0| ≤ B) :
    |∑ i, a i*x^(k i)| ≤ B := by
  obtain ⟨s, hs, he⟩ : ∃ s : ℝ, |s| = 1 ∧ x = s * |x| := by
    rcases le_total 0 x with h0 | h0
    · exact ⟨1, abs_one, by rw [one_mul, abs_of_nonneg h0]⟩
    · exact ⟨-1, by norm_num, by rw [abs_of_nonpos h0]; ring⟩
  let v (j : ℕ) := if j ≤ m then |x|^j else 0
  let w (j : ℕ) := v j - v (j+1)
  have hw (j : ℕ) : 0 ≤ w j := by
    unfold w v
    apply sub_nonneg.mpr
    split_ifs <;> first | omega | positivity | exact le_rfl |
      exact pow_le_pow_of_le_one (abs_nonneg _) hx (Nat.le_succ j)
  have ht : ∑ j ∈ range (m+1), w j = 1 := by
    unfold w
    rw [sum_range_sub']
    simp [v]
  have hsuf (i : ι) : (∑ j ∈ range (m+1), if k i ≤ j then w j else 0) = |x|^(k i) := by
    let f (j : ℕ) := v (max j (k i))
    have hw' (j : ℕ) : (if k i ≤ j then w j else 0) = f j - f (j+1) := by
      unfold f
      split
      · rename_i hle
        rw [max_eq_left hle, max_eq_left (by omega : k i ≤ j+1)]
      · rw [max_eq_right (by omega : j ≤ k i), max_eq_right (by omega : j+1 ≤ k i), sub_self]
    simp_rw [hw']
    rw [sum_range_sub', show f 0 = |x|^(k i) by simp [f,v,hk i],
      show f (m+1) = 0 by simp [f, v], sub_zero]
  let S (j : ℕ) := ∑ i, if k i ≤ j then a i * s^(k i) else 0
  have eq : ∑ i, a i*x^(k i) = ∑ j ∈ range (m+1), w j * S j := by
    unfold S
    simp_rw [Finset.mul_sum]
    rw [sum_comm (s := range (m+1))]
    apply sum_congr rfl
    intro i _
    calc
      _ = |x|^(k i) * (a i * s^(k i)) := by
        conv_lhs => rw [he, mul_pow]
        ring
      _ = _ := by rw [← hsuf i, sum_mul]; simp [mul_ite, ite_mul]
  rw [eq]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ j ∈ range (m+1), w j * B := by
      apply sum_le_sum
      intro j hj
      rw [abs_mul, abs_of_nonneg (hw j)]
      exact mul_le_mul_of_nonneg_left (h s hs j (Nat.le_of_lt_succ (mem_range.mp hj))) (hw j)
    _ = B := by rw [← sum_mul, ht, one_mul]

#print axioms abelD
end TypicalBH
