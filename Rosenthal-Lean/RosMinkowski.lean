import Mathlib.Analysis.MeanInequalities
import RosDyadic
open Finset RosSparse RosDyadic

namespace RosMinkowski

variable {I J : Type} [Fintype J] {q C : ℝ} {b m d : ℕ}

theorem finite_minkowski (f : ℕ → J → ℝ) (hf : ∀ k j, 0 ≤ f k j)
    (hq : 1 ≤ q) (K : ℕ) :
    (∑ j, (∑ k ∈ range K, f k j) ^ q) ^ (1 / q) ≤
      ∑ k ∈ range K, (∑ j, f k j ^ q) ^ (1 / q) := by
  have hp : 0 < q := lt_of_lt_of_le zero_lt_one hq
  induction K with
  | zero => simp [Real.zero_rpow hp.ne', Real.zero_rpow (inv_pos.mpr hp).ne']
  | succ k ih =>
    simp only [sum_range_succ]
    refine le_trans (Real.Lp_add_le_of_nonneg univ (f := fun j => ∑ l ∈ range k, f l j)
      (g := f k) hq (fun j _ => sum_nonneg fun l _ => hf l j) (fun j _ => hf k j)) ?_
    exact add_le_add ih le_rfl

theorem dyadic_minkowski (S : J → Finset I) (z : I → ℝ) (hz : ∀ i, 0 ≤ z i)
    (hq : 1 ≤ q) (hb : ∀ j, (S j).card ≤ b) :
    (∑ j, (∑ i ∈ S j, z i) ^ q) ^ (1 / q) ≤
      ∑ k ∈ range (Nat.log 2 b + 1), (2:ℝ)^k * (∑ j, ranked (S j) z (2^k) ^ q) ^ (1 / q) := by
  have hp : 0 < q := lt_of_lt_of_le zero_lt_one hq
  let f := fun (k : ℕ) (j : J) => (2:ℝ)^k * ranked (S j) z (2^k)
  have hf (k : ℕ) (j : J) : 0 ≤ f k j :=
    mul_nonneg (by positivity) (ranked_nonneg _ _ _)
  refine le_trans ?_ ((finite_minkowski f hf hq (Nat.log 2 b + 1)).trans ?_)
  · apply Real.rpow_le_rpow _ _ (one_div_pos.mpr hp).le
    · exact sum_nonneg fun j _ => Real.rpow_nonneg (sum_nonneg fun i _ => hz i) _
    · exact sum_le_sum fun j _ => Real.rpow_le_rpow (sum_nonneg fun i _ => hz i)
        (dyadic_bound _ _ (hb j)) hp.le
  · apply le_of_eq
    apply sum_congr rfl
    intro k _
    have h2 : (0:ℝ) ≤ 2^k := by positivity
    have ha : 0 ≤ ∑ j, ranked (S j) z (2^k) ^ q :=
      sum_nonneg fun j _ => Real.rpow_nonneg (ranked_nonneg _ _ _) _
    simp only [f, Real.mul_rpow h2 (ranked_nonneg _ _ _), ← Finset.mul_sum]
    rw [Real.mul_rpow (Real.rpow_nonneg h2 _) ha, one_div, Real.rpow_rpow_inv h2 hp.ne']

variable [Fintype I]

theorem sparse_sum (S : J → Finset I) (z : I → ℝ) (hz : ∀ i, 0 ≤ z i)
    (hq : 1 ≤ q) (hb : ∀ j, (S j).card ≤ b) (hb0 : 0 < b) (hC : 0 ≤ C)
    (bound : ∀ r : ℕ, 1 ≤ r → r ≤ b → ∑ j, ranked (S j) z r ^ q ≤
      C * ((d:ℝ) / (r:ℝ)^(q+1) + 1 / (r:ℝ)) * ∑ i, z i ^ q) :
    (∑ j, (∑ i ∈ S j, z i) ^ q) ^ (1 / q) ≤
      (∑ k ∈ range (Nat.log 2 b + 1), (2:ℝ)^k *
        (C * ((d:ℝ) / ((2:ℝ)^k)^(q+1) + 1 / (2:ℝ)^k)) ^ (1/q)) *
        (∑ i, z i ^ q) ^ (1/q) := by
  have hp : 0 < q := lt_of_lt_of_le zero_lt_one hq
  refine (dyadic_minkowski S z hz hq hb).trans ?_
  rw [Finset.sum_mul]
  apply sum_le_sum
  intro k hk
  have hr : (2:ℕ)^k ≤ b :=
    le_trans (Nat.pow_le_pow_right (by decide) (Nat.lt_succ_iff.mp (mem_range.mp hk)))
      (Nat.pow_log_le_self 2 hb0.ne')
  have h := bound (2^k) (Nat.one_le_pow k 2 (by decide)) hr
  simp only [Nat.cast_pow, Nat.cast_ofNat] at h
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hs : 0 ≤ ∑ i, z i ^ q := sum_nonneg fun i _ => Real.rpow_nonneg (hz i) _
  have ht : 0 ≤ ∑ j, ranked (S j) z (2^k) ^ q :=
    sum_nonneg fun j _ => Real.rpow_nonneg (ranked_nonneg _ _ _) _
  rw [← Real.mul_rpow (by positivity) hs]
  exact Real.rpow_le_rpow ht h (one_div_pos.mpr hp).le

theorem sparse_sum_from_counts [DecidableEq I] (S : J → Finset I) (z : I → ℝ)
    (hz : ∀ i, 0 ≤ z i) (hq : 1 ≤ q) (hb : ∀ j, (S j).card ≤ b) (hb0 : 0 < b)
    (hC : 0 ≤ C) (hs : (univ.filter fun i => 0 < z i).card ≤ m)
    (count : ∀ r : ℕ, 1 ≤ r → r ≤ b → ∀ A : Finset I, 1 ≤ A.card → A.card ≤ m →
      ((univ.filter fun j => r ≤ (S j ∩ A).card).card : ℝ) ≤
        C * A.card * ((d:ℝ) / (r:ℝ)^(q+1) + 1 / (r:ℝ))) :
    (∑ j, (∑ i ∈ S j, z i) ^ q) ^ (1 / q) ≤
      (∑ k ∈ range (Nat.log 2 b + 1), (2:ℝ)^k *
        (C * ((d:ℝ) / ((2:ℝ)^k)^(q+1) + 1 / (2:ℝ)^k)) ^ (1/q)) *
        (∑ i, z i ^ q) ^ (1/q) := by
  apply sparse_sum S z hz hq hb hb0 hC
  intro r hr hrb
  apply order_statistic_bound S z hr (lt_of_lt_of_le zero_lt_one hq) (by positivity) hz hs
  intro A ha ham
  rw [mul_right_comm]
  exact count r hr hrb A ha ham

#print axioms sparse_sum_from_counts
end RosMinkowski
