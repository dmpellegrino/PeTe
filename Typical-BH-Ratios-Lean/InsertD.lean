import MaximalD
import AbelD
namespace TypicalBH
open Finset

theorem insertD {m n : ℕ} (S : Finset (Fin n)) (w : IdxD m n → ℝ) (t : ℝ)
    (i : Fin n) (hi : i ∉ S) :
    overD (insert i S) w t ⊆ {a | ∃ j, j ≤ m ∧ a ∈ overD S (cutD w i j) t} ∪
    {a | ∃ j, j ≤ m ∧ a ∈ overD S (cutD (fun α => w α * (-1:ℝ)^α.val i) i j) t} := by
  rintro a ⟨x,hx⟩
  let b (α : IdxD m n) := a α * w α * ∏ j ∈ S, (x j).val ^ α.val j
  let k (α : IdxD m n) := α.val i
  have hk (α : IdxD m n) : k α ≤ m := by
    exact (single_le_sum (f := α.val) (fun _ _ => Nat.zero_le _) (mem_univ i)).trans_eq
      (mem_full.mp α.property)
  have he : t < |∑ α, b α * (x i).val ^ k α| := by
    simpa only [b, k, prod_insert hi, mul_assoc, mul_left_comm, mul_comm] using hx
  by_contra hn
  apply (not_le.mpr he)
  apply abelD b k m hk (abs_le.mpr (x i).property)
  intro s hs j hj
  by_contra! hb
  apply hn
  rcases eq_or_eq_neg_of_abs_eq (hs.trans abs_one.symm) with hp | hp
  · refine Or.inl ⟨j,hj,x,?_⟩
    simpa only [hp, abs_one, b, k, cutD, one_pow, mul_one, mul_ite, ite_mul, mul_zero, zero_mul] using hb
  · refine Or.inr ⟨j,hj,x,?_⟩
    simpa only [hp, abs_one, b, k, cutD, mul_ite, ite_mul, mul_zero, zero_mul, mul_assoc,
      mul_left_comm, mul_comm] using hb

#print axioms insertD
end TypicalBH
