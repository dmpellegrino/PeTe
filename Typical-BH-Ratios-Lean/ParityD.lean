import Full
namespace TypicalBH
open Finset

noncomputable def blockD (m n : ℕ) (i : Fin n) (b : Bool) :=
  (full m n).filter (fun α => decide (Even (α i)) = b)

theorem parityD {m n : ℕ} (hm : 0 < m) (hn : 2 ≤ n) (i : Fin n) (b : Bool) :
    (full m n).card ≤ (n+1)*(blockD m n i b).card := by
  classical
  have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn
  obtain ⟨u,hu⟩ := exists_ne i
  let move (α : Fin n → ℕ) (j : Fin n) (l : Fin n) :=
    α l + (if l = (if j = i then u else i) then 1 else 0) - (if l = j then 1 else 0)
  have inv (α : Fin n → ℕ) (j : Fin n) (hj : 0 < α j) (l : Fin n) :
      move α j l + (if l = j then 1 else 0) =
      α l + (if l = (if j = i then u else i) then 1 else 0) := by
    apply Nat.sub_add_cancel
    by_cases h : l = j
    · subst l; simp only [if_true]; omega
    · simp [h]
  have flip (α : Fin n → ℕ) (j : Fin n) (hj : 0 < α j) :
      Even (move α j i) ↔ ¬Even (α i) := by
    have h := inv α j hj i
    rw [Nat.even_iff, Nat.even_iff]
    by_cases hji : j = i
    · subst j; simp [Ne.symm hu] at h; omega
    · simp [hji, Ne.symm hji] at h; omega
  have donor (α : ↥(full m n)) : ∃ j, 0 < α.val j := by
    by_contra! h
    have hz : ∀ j, α.val j = 0 := fun j => Nat.eq_zero_of_le_zero (h j)
    have hh := mem_full.mp α.property
    simp [hz] at hh
    omega
  choose j hj using donor
  let f (α : ↥(full m n)) : Option (Fin n) × ↥(blockD m n i b) :=
    if h : decide (Even (α.val i)) = b then
      (none, ⟨α.val, mem_filter.mpr ⟨α.property,h⟩⟩)
    else (some (j α), ⟨move α.val (j α), by
      apply mem_filter.mpr
      constructor
      · apply mem_full.mpr
        have eq := Finset.sum_congr (s₁ := univ) rfl (fun l _ => inv α.val (j α) (hj α) l)
        simp only [sum_add_distrib, sum_ite_eq', mem_univ, if_true, mem_full.mp α.property] at eq
        omega
      · cases b
        · apply decide_eq_false_iff_not.mpr
          exact fun h0 => h (decide_eq_false_iff_not.mpr ((flip _ _ (hj α)).mp h0))
        · apply decide_eq_true_eq.mpr
          exact (flip _ _ (hj α)).mpr (fun h0 => h (decide_eq_true_eq.mpr h0))
      ⟩)
  have inj : Function.Injective f := by
    intro α β he
    unfold f at he
    split at he <;> split at he
    · exact Subtype.ext (congrArg (fun p => p.2.val) he)
    · exact (by simpa using congrArg Prod.fst he : False).elim
    · exact (by simpa using congrArg Prod.fst he : False).elim
    · have htag : j α = j β := Option.some.inj (congrArg Prod.fst he)
      have hg : move α.val (j α) = move β.val (j β) := congrArg (fun p => p.2.val) he
      apply Subtype.ext
      funext l
      have h1 := inv α.val (j α) (hj α) l
      have h2 := inv β.val (j β) (hj β) l
      rw [hg, htag] at h1
      omega
  simpa only [Fintype.card_coe, Fintype.card_prod, Fintype.card_option, Fintype.card_fin]
    using Fintype.card_le_of_injective f inj

#print axioms parityD
end TypicalBH
