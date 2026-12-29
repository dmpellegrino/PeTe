import VertexD
namespace TypicalBH
open Real

theorem swapD {n : ℕ} (x y : Fin n → Bool) (i j : Fin n)
    (hd : decide (x j = y j) = !(decide (x i = y i))) (a b : Fin n → ℕ)
    (h : ∀ k, b k + (if k=i then 1 else 0) = a k + (if k=j then 1 else 0)) :
    chiD y b * chiD x b = -(chiD y a * chiD x a) := by
  have hn : bitD (y i) * bitD (x i) ≠ 0 := by
    unfold bitD
    split_ifs <;> norm_num
  have he : bitD (y j) * bitD (x j) = -(bitD (y i) * bitD (x i)) := by
    cases hi : x i <;> cases hj : x j <;> cases hk : y i <;> cases hl : y j <;>
      simp [hi,hj,hk,hl,bitD] at hd ⊢
  apply mul_right_cancel₀ hn
  rw [mul_mul_mul_comm, moveChiD y a b i j h, moveChiD x a b i j h,
    mul_mul_mul_comm, he, mul_neg, neg_mul]

theorem unitCovD {m n : ℕ} [NeZero n] (x y : Fin n → Bool)
    (h : ∑ a : ↥(full m n), chiD y a.val * chiD x a.val ≤ (4/5:ℝ)*(full m n).card) :
    inner ℝ (unitD m x) (unitD m y) ≤ 4/5 := by
  have hp : 0 < ((full m n).card:ℝ) := by rw [← Fintype.card_coe]; positivity
  rw [unitD, unitD, real_inner_smul_left, real_inner_smul_right, ← mul_assoc,
    ← sq, inv_pow, sq_sqrt hp.le, inv_mul_eq_div, div_le_iff₀ hp]
  simpa [PiLp.inner_apply, vertexD] using h
#print axioms swapD
#print axioms unitCovD
end TypicalBH
