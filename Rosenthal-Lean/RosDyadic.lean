import RosSparse
import Mathlib.Data.Nat.Log

/-! The dyadic step in Lemma 2.2. Keep all entries strictly above the given
ranked value, padding this set with arbitrary ties or smaller entries.
This avoids choosing one global ordering for the ties. -/
namespace RosDyadic
open Finset RosSparse
variable {I : Type}

theorem above_rank (S : Finset I) (z : I → ℝ) {r : ℕ} (hr : 0 < r) :
    (S.filter fun i => ranked S z r < z i).card < r := by
  let T := S.filter fun i => ranked S z r < z i
  by_contra! h
  have ht : T.Nonempty := card_pos.mp (hr.trans_le h)
  let a := (T.image z).min' (ht.image z)
  obtain ⟨i, hi, hzi⟩ := mem_image.mp (show a ∈ T.image z from min'_mem _ _)
  have ha : ranked S z r < a := hzi ▸ (mem_filter.mp hi).2
  refine not_le_of_gt ha (le_ranked_of_card S z hr a (h.trans (card_le_card ?_)))
  intro j hj
  exact mem_filter.mpr ⟨(mem_filter.mp hj).1, min'_le _ _ (mem_image_of_mem _ hj)⟩

theorem partial_dyadic (S : Finset I) (z : I → ℝ) (K : ℕ)
    (T : Finset I) (ht : T ⊆ S) (hK : T.card < 2 ^ K) :
    ∑ i ∈ T, z i ≤ ∑ k ∈ range K, (2:ℝ)^k * ranked S z (2^k) := by
  classical
  induction K generalizing T with
  | zero =>
    rw [pow_zero] at hK
    have he : T = ∅ := card_eq_zero.mp (by omega)
    simp [he]
  | succ k ih =>
    rw [sum_range_succ]
    have hp : 0 < (2:ℕ)^k := pow_pos (by decide) _
    let a := ranked S z (2^k)
    have ha : 0 ≤ a := ranked_nonneg _ _ _
    by_cases hsmall : T.card < 2^k
    · exact (ih T ht hsmall).trans (le_add_of_nonneg_right (mul_nonneg
        (pow_nonneg (by norm_num) _) ha))
    let H := T.filter fun i => a < z i
    have hc : H.card < 2^k := by
      apply lt_of_le_of_lt _ (above_rank S z hp)
      exact card_le_card (filter_subset_filter _ ht)
    obtain ⟨U, hHU, hUT, hU⟩ := exists_subsuperset_card_eq (filter_subset (fun i => a < z i) T)
      (show H.card ≤ 2^k - 1 by omega) (by omega)
    have hrest : (T \ U).card ≤ 2^k := by
      rw [card_sdiff hUT, hU]
      rw [pow_succ] at hK
      omega
    have low (i : I) (hi : i ∈ T \ U) : z i ≤ a := by
      obtain ⟨hit, hiu⟩ := mem_sdiff.mp hi
      exact le_of_not_gt fun h => hiu (hHU (mem_filter.mpr ⟨hit, h⟩))
    rw [← sum_sdiff hUT, add_comm]
    refine add_le_add (ih U (Subset.trans hUT ht) (by omega)) ?_
    calc
      ∑ i ∈ T \ U, z i ≤ ∑ _i ∈ T \ U, a := sum_le_sum low
      _ = ((T \ U).card : ℝ) * a := by rw [sum_const, nsmul_eq_mul]
      _ ≤ (2:ℝ)^k * a := mul_le_mul_of_nonneg_right (by exact_mod_cast hrest) ha

theorem dyadic_bound (S : Finset I) (z : I → ℝ) {b : ℕ} (hb : S.card ≤ b) :
    ∑ i ∈ S, z i ≤ ∑ k ∈ range (Nat.log 2 b + 1), (2:ℝ)^k * ranked S z (2^k) :=
  partial_dyadic S z _ S (Subset.refl _)
    (lt_of_le_of_lt hb (Nat.lt_pow_succ_log_self (by decide : 1 < 2) b))

#print axioms dyadic_bound
end RosDyadic
