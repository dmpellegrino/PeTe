import Full
namespace TypicalBH
open Finset
noncomputable section
variable {n m : ℕ}
def edgeMove (i j : Fin n) (a : Fin n → ℕ) (k : Fin n) :=
  a k - (if k = i then 1 else 0) + (if k = j then 1 else 0)

lemma edgeMem (i j : Fin n) (a : Fin n → ℕ) (ha : a ∈ full m n) (hp : 0 < a i) :
    edgeMove i j a ∈ full m n := by
  have eq (k : Fin n) : edgeMove i j a k + (if k = i then 1 else 0) =
      a k + (if k = j then 1 else 0) := by
    unfold edgeMove
    by_cases h : k = i
    · subst k; simp; omega
    · simp [h]
  have h := sum_congr (s₁ := univ) rfl (fun k _ => eq k)
  rw [sum_add_distrib, sum_add_distrib, mem_full.mp ha] at h
  simpa using h

lemma edgeInv (i j : Fin n) (a : Fin n → ℕ) (hp : 0 < a i) :
    edgeMove j i (edgeMove i j a) = a := by
  ext k
  unfold edgeMove
  by_cases h : k = i
  · subst k; split_ifs <;> omega
  · simp [h]

private def shiftD (a : ↥(full m n)) (i j : Fin n) : ↥(full m n) :=
  if h : 0 < a.val i then ⟨edgeMove i j a.val, edgeMem i j a.val a.property h⟩ else a

private lemma shiftPos (a : ↥(full m n)) (i j : Fin n) (hi : 0 < a.val i) :
    0 < (shiftD a i j).val j := by simp [shiftD, hi, edgeMove]

private lemma shiftInv (a : ↥(full m n)) (i j : Fin n) (hi : 0 < a.val i) :
    shiftD (shiftD a i j) j i = a := by
  have h := shiftPos a i j hi
  conv_lhs => unfold shiftD
  simp only [shiftD] at h
  rw [dif_pos h]
  apply Subtype.ext
  simp only [dif_pos hi, edgeInv i j a.val hi]

private lemma shiftSum (F : ↥(full m n) → ℝ) (hp : ∀ a, 0 ≤ F a) (i j : Fin n) :
    (∑ a : ↥(full m n), (a.val i : ℝ) * F (shiftD a i j)) ≤
    ∑ b : ↥(full m n), if 0 < b.val j then ((b.val i : ℝ)+1)*F b else 0 := by
  let U := fun k : Fin n => univ.filter (fun a : ↥(full m n) => 0 < a.val k)
  have changeVar : (∑ a ∈ U i, (a.val i : ℝ) * F (shiftD a i j)) =
      ∑ b ∈ U j, ((shiftD b j i).val i : ℝ) * F b := by
    refine sum_bij' (fun a _ => shiftD a i j) (fun b _ => shiftD b j i)
      (fun a h => mem_filter.mpr ⟨mem_univ _, shiftPos a i j (mem_filter.mp h).2⟩)
      (fun b h => mem_filter.mpr ⟨mem_univ _, shiftPos b j i (mem_filter.mp h).2⟩)
      (fun a h => shiftInv a i j (mem_filter.mp h).2)
      (fun b h => shiftInv b j i (mem_filter.mp h).2) ?_
    intro a h; rw [shiftInv a i j (mem_filter.mp h).2]
  rw [← sum_filter, ← sum_filter_of_ne (p := fun a : ↥(full m n) => 0 < a.val i)
      (f := fun a => (a.val i : ℝ) * F (shiftD a i j))
      (by intro a _ h; by_contra hn; exact h (by simp [Nat.eq_zero_of_not_pos hn])), changeVar]
  apply sum_le_sum
  intro b h
  apply mul_le_mul_of_nonneg_right _ (hp b)
  have hh : (shiftD b j i).val i ≤ b.val i + 1 := by
    simp only [shiftD, dif_pos (mem_filter.mp h).2, edgeMove, if_true]
    omega
  exact_mod_cast hh

private lemma shiftBound (a : ↥(full m n)) (F : ℝ) (hp : 0 ≤ F) :
    (∑ i, ∑ j, if 0 < a.val j then ((a.val i : ℝ)+1)*F else 0) ≤
      2*(m:ℝ)*n*F := by
  let U := univ.filter (fun j => 0 < a.val j)
  have hn : U.card ≤ n := by simpa using card_le_univ U
  have hm : U.card ≤ m := by
    rw [← mem_full.mp a.property]
    calc
      U.card = ∑ _j ∈ U, 1 := by simp
      _ ≤ ∑ j ∈ U, a.val j := sum_le_sum fun j hj => (mem_filter.mp hj).2
      _ ≤ _ := sum_le_sum_of_subset (subset_univ _)
  have ha : (∑ i, (a.val i : ℝ)) = m := by exact_mod_cast mem_full.mp a.property
  simp_rw [← sum_filter, sum_const, nsmul_eq_mul]
  rw [← mul_sum, ← sum_mul, sum_add_distrib, ha, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, ← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ hp
  change (U.card : ℝ) * (m+n) ≤ _
  nlinarith [show (U.card : ℝ) ≤ n by exact_mod_cast hn, show (U.card : ℝ) ≤ m by exact_mod_cast hm]

theorem edgeD {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (f : ↥(full m n) → ℝ) (hf : ∀ a, |f a| = 1)
    (h : ∀ a : ↥(full m n), ∀ i : Fin n, 0 < a.val i → ∃ S : Finset (Fin n),
      n ≤ 4*S.card ∧ ∀ j ∈ S, ∀ b : ↥(full m n),
      (∀ k, b.val k + (if k=i then 1 else 0) = a.val k + (if k=j then 1 else 0)) →
      f b = -f a) : ∑ a, f a ≤ (4/5:ℝ)*(full m n).card := by
  let F := fun a => 1 - f a
  have hp (a) : 0 ≤ F a := sub_nonneg.mpr ((le_abs_self _).trans_eq (hf a))
  let W := fun (a : ↥(full m n)) (i j : Fin n) => (a.val i:ℝ) * F (shiftD a i j)
  have out (a : ↥(full m n)) :
      (m:ℝ)*n/4 * (1+f a) ≤ ∑ i, ∑ j, W a i j := by
    have ha : (∑ i, (a.val i : ℝ)) = m := by exact_mod_cast mem_full.mp a.property
    rw [← ha, sum_mul, sum_div, sum_mul]
    apply sum_le_sum
    intro i _
    by_cases hi : 0 < a.val i
    · obtain ⟨S,hS,hf'⟩ := h a i hi
      have hs : (n:ℝ) ≤ 4*S.card := by exact_mod_cast hS
      refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (subset_univ S)
        (f := W a i) (fun j _ _ => mul_nonneg (Nat.cast_nonneg _) (hp _)))
      have eq (j) (hj : j ∈ S) : W a i j = (a.val i:ℝ) * (1+f a) := by
        have h1 := hf' j hj (shiftD a i j) (by
          intro k
          simp only [shiftD, dif_pos hi, edgeMove]
          by_cases hk : k = i
          · subst k; simp; omega
          · simp [hk])
        simp [W,F,h1]
      rw [sum_congr rfl eq, sum_const, nsmul_eq_mul]
      have hnn : 0 ≤ 1 + f a := by linarith [(abs_le.mp (hf a).le).1]
      linarith only [mul_le_mul_of_nonneg_left hs
        (mul_nonneg (Nat.cast_nonneg (a.val i) : (0:ℝ) ≤ _) hnn)]
    · simp [W,Nat.eq_zero_of_not_pos hi]
  let V := fun (a : ↥(full m n)) (i j : Fin n) =>
    if 0 < a.val j then ((a.val i:ℝ)+1)*F a else 0
  have swap (G : ↥(full m n) → Fin n → Fin n → ℝ) :
      (∑ a, ∑ i, ∑ j, G a i j) = ∑ i, ∑ j, ∑ a, G a i j := by
    rw [sum_comm]; apply sum_congr rfl; intros; rw [sum_comm]
  have tot : (∑ a, ∑ i, ∑ j, W a i j) ≤ ∑ a, ∑ i, ∑ j, V a i j := by
    rw [swap, swap V]
    exact sum_le_sum fun i _ => sum_le_sum fun j _ => shiftSum F hp i j
  have result := (sum_le_sum (s := univ) (fun a _ => out a)).trans
    (tot.trans (sum_le_sum fun a _ => shiftBound a (F a) (hp a)))
  unfold F at result
  rw [← mul_sum, ← mul_sum, sum_add_distrib, sum_sub_distrib, sum_const, card_univ,
    Fintype.card_coe, nsmul_eq_mul, mul_one] at result
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < (m:ℝ)*n)
  linarith only [result, show (0:ℝ) ≤ (m:ℝ)*n*(full m n).card by positivity]

#print axioms edgeD
end
end TypicalBH
