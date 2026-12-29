import Full

namespace TypicalBH
open Finset
noncomputable section
variable {n m : ℕ}

lemma coordTotal (m : ℕ) (i : Fin n) :
    (∑ a ∈ full m n, (a i : ℝ)) * n = (full m n).card * (m:ℝ) := by
  have symm (j : Fin n) : (∑ a ∈ full m n, (a i : ℝ)) = ∑ a ∈ full m n, (a j : ℝ) := by
    let e := Equiv.swap i j
    have mem (a : Fin n → ℕ) (ha : a ∈ full m n) : a ∘ e ∈ full m n := by
      rw [mem_full, show (∑ k, (a ∘ e) k) = ∑ k, a k from Equiv.sum_comp e a]
      exact mem_full.mp ha
    refine sum_bij' (fun a _ => a ∘ e) (fun a _ => a ∘ e) mem mem ?_ ?_ ?_
    · intro a _; ext k; simp [e]
    · intro a _; ext k; simp [e]
    · intro a _; simp [e]
  calc
    _ = ∑ _j : Fin n, ∑ a ∈ full m n, (a i : ℝ) := by simp [mul_comm]
    _ = ∑ j : Fin n, ∑ a ∈ full m n, (a j : ℝ) := sum_congr rfl (fun j _ => symm j)
    _ = _ := by
      rw [sum_comm]
      have he (a) (ha : a ∈ full m n) : ∑ j, (a j : ℝ) = m := by exact_mod_cast mem_full.mp ha
      rw [sum_congr rfl he]; simp

def moveUnit (i j : Fin n) (a : Fin n → ℕ) (k : Fin n) :=
  a k - (if k = i then 1 else 0) + (if k = j then 1 else 0)

lemma moveMem (i j : Fin n) (a : Fin n → ℕ) (ha : a ∈ full m n) (hp : 0 < a i) :
    moveUnit i j a ∈ full m n := by
  have eq (k : Fin n) : moveUnit i j a k + (if k = i then 1 else 0) =
      a k + (if k = j then 1 else 0) := by
    unfold moveUnit
    by_cases h : k = i
    · subst k; simp; omega
    · simp [h]
  have h := sum_congr (s₁ := univ) rfl (fun k _ => eq k)
  rw [sum_add_distrib, sum_add_distrib, mem_full.mp ha] at h
  simpa using h

lemma moveInv (i j : Fin n) (a : Fin n → ℕ) (hp : 0 < a i) :
    moveUnit j i (moveUnit i j a) = a := by
  ext k
  unfold moveUnit
  by_cases h : k = i
  · subst k; split_ifs <;> omega
  · simp [h]

lemma transfer (m : ℕ) (i j : Fin n) (hij : i ≠ j) :
    (∑ a ∈ full m n, (a i : ℝ)^2) - (∑ a ∈ full m n, (a i : ℝ)) =
      2 * ∑ a ∈ full m n, (a i : ℝ) * a j := by
  let f := fun a : Fin n → ℕ => (a i : ℝ) * (a i - 1 : ℝ) * (a j + 1 : ℝ)
  let g := fun a : Fin n → ℕ => (a i + 1 : ℝ) * a i * a j
  have aux (k l : Fin n) (a) (ha : a ∈ (full m n).filter (fun a => 0 < a k)) :
      moveUnit k l a ∈ (full m n).filter (fun a => 0 < a l) := by
    obtain ⟨h,hp⟩ := mem_filter.mp ha
    exact mem_filter.mpr ⟨moveMem k l a h hp, by simp [moveUnit]⟩
  have eq : ∑ a ∈ full m n, f a = ∑ a ∈ full m n, g a := by
    rw [← sum_filter_of_ne (p := fun a => 0 < a i) (f := f)
        (by intro a _ h; by_contra hn; exact h (by simp [f, Nat.eq_zero_of_not_pos hn])),
      ← sum_filter_of_ne (p := fun a => 0 < a j) (f := g)
        (by intro a _ h; by_contra hn; exact h (by simp [g, Nat.eq_zero_of_not_pos hn]))]
    refine sum_bij' (fun a _ => moveUnit i j a) (fun a _ => moveUnit j i a)
      (aux i j) (aux j i) (fun a ha => moveInv i j a (mem_filter.mp ha).2)
      (fun a ha => moveInv j i a (mem_filter.mp ha).2) ?_
    intro a ha
    have hp : 1 ≤ a i := (mem_filter.mp ha).2
    simp [g, f, moveUnit, hij, hij.symm, Nat.cast_sub hp]
  rw [← sub_eq_zero, ← sum_sub_distrib, mul_sum, ← sum_sub_distrib]
  rw [← sub_eq_zero, ← sum_sub_distrib] at eq
  refine Eq.trans (sum_congr rfl ?_) eq
  intro a _
  unfold f g
  ring

theorem supportMean (m : ℕ) (i : Fin n) :
    (∑ a ∈ full m n, (a i : ℝ)) / (full m n).card = (m : ℝ) / n := by
  have hn : 0 < n := Nat.zero_lt_of_lt i.isLt
  have hc : 0 < (full m n).card := by rw [full_card m n hn]; exact Nat.choose_pos (by omega)
  rw [div_eq_div_iff (by positivity) (by positivity), coordTotal, mul_comm]

theorem supportCovariance (m : ℕ) (i j : Fin n) :
    (∑ a ∈ full m n, ((a i : ℝ) - (m:ℝ)/n) * ((a j : ℝ) - (m:ℝ)/n)) /
      (full m n).card =
    (m:ℝ) * (m+n) / (n*(n+1):ℝ) * ((if i = j then 1 else 0) - 1/(n:ℝ)) := by
  have hn : 0 < n := Nat.zero_lt_of_lt i.isLt
  have hc : 0 < (full m n).card := by rw [full_card m n hn]; exact Nat.choose_pos (by omega)
  let A := fun k : Fin n => ∑ a ∈ full m n, (a k : ℝ)
  let B := fun k : Fin n => ∑ a ∈ full m n, (a i : ℝ) * a k
  let D := ∑ a ∈ full m n, (a i : ℝ)^2
  have pair (k : Fin n) : 2 * B k = D - A i + (if i = k then D + A i else 0) := by
    by_cases h : i = k
    · subst k
      simp only [B, D, if_true, sq]
      ring
    · rw [if_neg h, add_zero]
      exact (transfer m i k h).symm
  have row : ∑ k, B k = A i * m := by
    unfold B A
    rw [sum_comm, sum_mul]
    apply sum_congr rfl
    intro a ha
    rw [← mul_sum]
    have ht : ∑ k, (a k : ℝ) = m := by exact_mod_cast mem_full.mp ha
    rw [ht]
  have diag : D * (n+1:ℝ) = A i * (2*m+n-1:ℝ) := by
    have H := sum_congr (s₁ := univ) rfl (fun k _ => pair k)
    rw [← mul_sum, row, sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at H
    simp only [sum_ite_eq, mem_univ, if_true] at H
    linarith
  have aa (k : Fin n) : A k = ((full m n).card : ℝ) * m / n :=
    (eq_div_iff (by positivity : (n:ℝ) ≠ 0)).mpr (coordTotal m k)
  have dd := (eq_div_iff (by positivity : (n+1:ℝ) ≠ 0)).mpr diag
  have bb := congrArg (fun x : ℝ => x / 2) (pair j)
  rw [mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)] at bb
  simp_rw [sub_mul, mul_sub, sum_sub_distrib, ← sum_mul, ← mul_sum, sum_const, nsmul_eq_mul]
  change (B j - A i * _ - (_ * A j - _)) / _ = _
  rw [bb, dd, aa, aa]
  split_ifs <;> field_simp <;> ring

#print axioms supportMean
#print axioms supportCovariance
end
end TypicalBH

