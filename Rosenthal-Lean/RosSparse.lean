import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace RosSparse
open Finset
variable {I J : Type} [Fintype I] [Fintype J]

private theorem layer_step (u : J → ℝ) (v : I → ℝ) {C a b : ℝ}
    (hC : 0 ≤ C) (hab : a ≤ b)
    (gap : ∀ j, u j < b → u j ≤ a)
    (count : ((univ.filter (fun j => b ≤ u j)).card : ℝ) ≤
      C * (univ.filter (fun i => b ≤ v i)).card)
    (prev : ∑ j, min (u j) a ≤ C * ∑ i, min (v i) a) :
    ∑ j, min (u j) b ≤ C * ∑ i, min (v i) b := by
  have aux {X : Type} [Fintype X] (w : X → ℝ) :
      ((univ.filter (fun i => b ≤ w i)).card : ℝ) * (b-a) =
        ∑ i, if b ≤ w i then b-a else 0 := by
    rw [← sum_filter, sum_const, nsmul_eq_mul]
  have hu : ∑ j, min (u j) b - ∑ j, min (u j) a =
      ((univ.filter (fun j => b ≤ u j)).card : ℝ) * (b-a) := by
    rw [aux, ← sum_sub_distrib]
    apply sum_congr rfl
    intro j _
    split
    · next h => rw [min_eq_right h, min_eq_right (hab.trans h)]
    · next h =>
      have h' := gap j (lt_of_not_ge h)
      rw [min_eq_left h', min_eq_left (h'.trans hab), sub_self]
  have hv : ((univ.filter (fun i => b ≤ v i)).card : ℝ) * (b-a) ≤
      ∑ i, min (v i) b - ∑ i, min (v i) a := by
    rw [aux, ← sum_sub_distrib]
    apply sum_le_sum
    intro i _
    split
    · next h => rw [min_eq_right h, min_eq_right (hab.trans h)]
    · exact sub_nonneg.mpr (min_le_min le_rfl hab)
  have h := mul_le_mul_of_nonneg_right count (sub_nonneg.mpr hab)
  rw [mul_assoc, ← hu] at h
  linarith only [h.trans (mul_le_mul_of_nonneg_left hv hC), prev]

theorem layer_bound (u : J → ℝ) (v : I → ℝ) {C : ℝ}
    (hu : ∀ j, 0 ≤ u j) (hv : ∀ i, 0 ≤ v i) (hC : 0 ≤ C)
    (count : ∀ b : ℝ, 0 < b → ((univ.filter (fun j => b ≤ u j)).card : ℝ) ≤
      C * (univ.filter (fun i => b ≤ v i)).card) :
    ∑ j, u j ≤ C * ∑ i, v i := by
  have zero : ∑ j, min (u j) 0 ≤ C * ∑ i, min (v i) 0 := by
    simp [min_eq_right, hu, hv]
  have claim (s : Finset ℝ) (pos : ∀ x ∈ s, 0 < x)
      (b : ℝ) (hb : 0 < b) (lt : ∀ x ∈ s, x < b)
      (sub : ∀ j, u j < b → 0 < u j → u j ∈ s) :
      ∑ j, min (u j) b ≤ C * ∑ i, min (v i) b := by
    induction s using Finset.induction_on_max generalizing b with
    | h0 =>
      apply layer_step u v hC hb.le _ (count b hb) zero
      intro j hj
      exact le_of_not_gt fun h => Finset.not_mem_empty _ (sub j hj h)
    | @step a s ha ih =>
      have ab := lt a (mem_insert_self _ _)
      have pa := pos a (mem_insert_self _ _)
      apply layer_step u v hC ab.le _ (count b hb)
      · apply ih (fun x hx => pos x (mem_insert_of_mem hx)) a pa ha
        intro j hj hp
        exact (mem_insert.mp (sub j (hj.trans ab) hp)).resolve_left hj.ne
      · intro j hj
        refine le_of_not_gt ?_
        intro h
        rcases mem_insert.mp (sub j hj (pa.trans h)) with he | he
        · exact h.ne' he
        · exact not_le_of_gt (ha _ he) h.le
  let b := (insert 1 (univ.image u)).max' (insert_nonempty _ _)
  have hb : 0 < b := lt_of_lt_of_le zero_lt_one (le_max' _ _ (mem_insert_self _ _))
  have ub (j : J) : u j ≤ b := le_max' _ _ (mem_insert_of_mem (mem_image_of_mem _ (mem_univ j)))
  have H := claim ((univ.image u).filter fun x => 0 < x ∧ x < b)
    (fun _ hx => (mem_filter.mp hx).2.1) b hb (fun _ hx => (mem_filter.mp hx).2.2)
    (fun j hj hp => mem_filter.mpr ⟨mem_image_of_mem _ (mem_univ j), hp, hj⟩)
  simpa only [min_eq_left (ub _)] using
    H.trans (mul_le_mul_of_nonneg_left (sum_le_sum (fun i _ => min_le_left (v i) b)) hC)

/-- The r-th value from the top (zero if fewer than r entries). -/
noncomputable def ranked (S : Finset I) (z : I → ℝ) (r : ℕ) : ℝ :=
  (insert 0 ((S.image z).filter fun t => r ≤ (S.filter (fun i => t ≤ z i)).card)).max'
    (insert_nonempty _ _)

omit [Fintype I] in
theorem ranked_nonneg (S : Finset I) (z : I → ℝ) (r : ℕ) : 0 ≤ ranked S z r :=
  le_max' _ _ (mem_insert_self _ _)

omit [Fintype I] in
theorem ranked_count (S : Finset I) (z : I → ℝ) (r : ℕ) (h : 0 < ranked S z r) :
    r ≤ (S.filter (fun i => ranked S z r ≤ z i)).card := by
  have H : ranked S z r ∈ insert 0
      ((S.image z).filter fun t => r ≤ (S.filter (fun i => t ≤ z i)).card) :=
    max'_mem _ _
  exact (mem_filter.mp ((mem_insert.mp H).resolve_left h.ne')).2

/-- Lemma 2.2: convert the block counts in (2.2) into the power-sum estimate.
    The coefficient C absorbs the r-dependent factor appearing there. -/
theorem order_statistic_bound [DecidableEq I] (S : J → Finset I) (z : I → ℝ)
    {m r : ℕ} {q C : ℝ} (hr : 0 < r) (hq : 0 < q) (hC : 0 ≤ C)
    (hz : ∀ i, 0 ≤ z i) (hs : (univ.filter fun i => 0 < z i).card ≤ m)
    (count : ∀ A : Finset I, 1 ≤ A.card → A.card ≤ m →
      ((univ.filter fun j => r ≤ (S j ∩ A).card).card : ℝ) ≤ C * A.card) :
    ∑ j, ranked (S j) z r ^ q ≤ C * ∑ i, z i ^ q := by
  apply layer_bound (fun j => ranked (S j) z r ^ q) (fun i => z i ^ q)
    (fun j => Real.rpow_nonneg (ranked_nonneg _ _ _) _)
    (fun i => Real.rpow_nonneg (hz i) _) hC
  intro b hb
  let A := univ.filter fun i => b ≤ z i ^ q
  have ha : A.card ≤ m := by
    refine le_trans (card_le_card ?_) hs
    intro i hi
    have h := (mem_filter.mp hi).2
    refine mem_filter.mpr ⟨mem_univ _, lt_of_le_of_ne (hz i) ?_⟩
    intro e
    rw [← e, Real.zero_rpow hq.ne'] at h
    exact not_le_of_gt hb h
  have sub : (univ.filter fun j => b ≤ ranked (S j) z r ^ q) ⊆
      (univ.filter fun j => r ≤ (S j ∩ A).card) := by
    intro j hj
    have h := (mem_filter.mp hj).2
    have hp : 0 < ranked (S j) z r := by
      refine lt_of_le_of_ne (ranked_nonneg _ _ _) ?_
      intro e
      rw [← e, Real.zero_rpow hq.ne'] at h
      exact not_le_of_gt hb h
    refine mem_filter.mpr ⟨mem_univ _, (ranked_count _ _ _ hp).trans (card_le_card ?_)⟩
    intro i hi
    obtain ⟨his, hle⟩ := mem_filter.mp hi
    exact mem_inter.mpr ⟨his, mem_filter.mpr ⟨mem_univ _,
      h.trans (Real.rpow_le_rpow hp.le hle hq.le)⟩⟩
  refine le_trans (Nat.cast_le.mpr (card_le_card sub)) ?_
  by_cases he : A = ∅
  · change _ ≤ C * (A.card : ℝ)
    simp [he, hr.ne']
  · exact count A (card_pos.mpr (nonempty_iff_ne_empty.mpr he)) ha

/- Converse superlevel test: enough large coordinates force a lower bound
    for the ranked value. -/
omit [Fintype I] in
theorem le_ranked_of_card (S : Finset I) (z : I → ℝ) {r : ℕ} (hr : 0 < r)
    (a : ℝ) (h : r ≤ (S.filter (fun i => a ≤ z i)).card) :
    a ≤ ranked S z r := by
  let T := S.filter (fun i => a ≤ z i)
  have ht : T.Nonempty := card_pos.mp (hr.trans_le h)
  let b := (T.image z).min' (ht.image z)
  obtain ⟨i, hi, hzi⟩ := mem_image.mp (show b ∈ T.image z from min'_mem _ _)
  have hb : a ≤ b := hzi ▸ (mem_filter.mp hi).2
  refine hb.trans ?_
  unfold ranked
  apply le_max'
  apply mem_insert_of_mem
  refine mem_filter.mpr ⟨?_, h.trans (card_le_card ?_)⟩
  · exact mem_image.mpr ⟨i, (mem_filter.mp hi).1, hzi⟩
  · intro j hj
    exact mem_filter.mpr ⟨(mem_filter.mp hj).1, min'_le _ _ (mem_image_of_mem _ hj)⟩

#print axioms order_statistic_bound
#print axioms le_ranked_of_card
end RosSparse
