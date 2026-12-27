import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.MeanInequalitiesPow
import RosScale
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
namespace RosRound
open Real

lemma raw_bounds {n w α : ℝ} (hn : 0 < n) (hα : 0 < α) (hl : n^(-α) < w)
    (hu : w ≤ n^(-α/2)) : 1 < n*w^(1/α) ∧ n*w^(1/α) ≤ √n := by
  have hw := (rpow_pos_of_pos hn _).trans hl
  have h1 := mul_lt_mul_of_pos_left
    (rpow_lt_rpow (rpow_nonneg hn.le _) hl (by positivity : 0 < 1/α)) hn
  have h2 := mul_le_mul_of_nonneg_left
    (rpow_le_rpow hw.le hu (by positivity : 0 ≤ 1/α)) hn.le
  rw [← rpow_mul hn.le, show -α * (1/α) = -1 by field_simp, rpow_neg_one,
    mul_inv_cancel₀ hn.ne'] at h1
  rw [← rpow_mul hn.le] at h2
  refine ⟨h1,h2.trans_eq ?_⟩
  rw [sqrt_eq_rpow, show (1:ℝ)/2 = 1 + (-α/2)*(1/α) by field_simp; ring,
    rpow_add hn, rpow_one]

theorem rounding {n : ℕ} {w α : ℝ} (hn : 0<n) (hα : 0<α)
    (hl : (n:ℝ)^(-α) < w) (hu : w ≤ (n:ℝ)^(-α/2)) :
    let b₀ := (n:ℝ)*w^(1/α)
    let b := ⌈b₀⌉₊
    let m := ⌈(n:ℝ)/b⌉₊
    0 < b ∧ 0 < m ∧ n ≤ m*b ∧ m*b ≤ 2*n ∧ b₀ ≤ b ∧ (b:ℝ) ≤ 2*b₀ ∧
      b₀/(2*n) ≤ 1/(m:ℝ) ∧ 1/(m:ℝ) ≤ 2*b₀/n := by
  intro b₀ b m
  have hn' : 0 < (n:ℝ) := by positivity
  have hn1 : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  obtain ⟨(h1 : 1 < b₀), (h2 : b₀ ≤ √(n:ℝ))⟩ := raw_bounds hn' hα hl hu
  have hp := zero_lt_one.trans h1
  have hb : 0 < b := Nat.ceil_pos.mpr hp
  have hm : 0 < m := Nat.ceil_pos.mpr (by positivity : 0 < (n:ℝ)/b)
  have hb' : 0 < (b:ℝ) := by positivity
  have hbn : (b:ℝ) ≤ n := by
    have hbn0 : b ≤ n := Nat.ceil_le.mpr (h2.trans (by
      rw [sqrt_eq_rpow]
      exact (rpow_le_rpow_of_exponent_le hn1 (by norm_num : (1:ℝ)/2 ≤ 1)).trans_eq (rpow_one _)))
    exact_mod_cast hbn0
  have hb1 : b₀ ≤ b := Nat.le_ceil _
  have hb2 : (b:ℝ) ≤ 2*b₀ := by
    have ht : (b:ℝ) < b₀+1 := Nat.ceil_lt_add_one hp.le
    linarith
  have hmb : (n:ℝ) ≤ (m:ℝ)*b := (div_le_iff₀ hb').mp (Nat.le_ceil _)
  have hmb' : (m:ℝ)*b ≤ 2*n := by
    have ht : (m:ℝ) < (n:ℝ)/b + 1 := Nat.ceil_lt_add_one (by positivity)
    have hh := (lt_div_iff₀ hb').mp (show (m:ℝ)-1 < (n:ℝ)/b by linarith)
    linarith
  refine ⟨hb, hm, by exact_mod_cast hmb, by exact_mod_cast hmb', hb1, hb2, ?_, ?_⟩
  · rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul, mul_comm]
    exact (mul_le_mul_of_nonneg_left hb1 (Nat.cast_nonneg _)).trans hmb'
  · rw [div_le_div_iff₀ (by positivity) hn', one_mul, mul_comm (2*b₀)]
    exact hmb.trans (mul_le_mul_of_nonneg_left hb2 (Nat.cast_nonneg _))

theorem weight_comparison {n m : ℕ} {p w : ℝ} (hn : 0<n) (hm : 0<m) (hp : 2<p)
    (hw : 0≤w) (hl : ((n:ℝ)*w^(1/(1/2-1/p)))/(2*n) ≤ 1/(m:ℝ))
    (hu : 1/(m:ℝ) ≤ 2*((n:ℝ)*w^(1/(1/2-1/p)))/n) :
    w^p ≤ (2:ℝ)^(p/2-1)*(m:ℝ)^(1-p/2) ∧
    (m:ℝ)^(1-p/2) ≤ (2:ℝ)^(p/2-1)*w^p := by
  have hn' : 0 < (n:ℝ) := by positivity
  let u := (n:ℝ)*w^(1/(1/2-1/p))/n
  have hu0 : 0 ≤ u := by unfold u; positivity
  have hL : u ≤ 2*(1/(m:ℝ)) := by
    calc
      _ = 2*(((n:ℝ)*w^(1/(1/2-1/p)))/(2*n)) := by unfold u; ring
      _ ≤ _ := by gcongr
  have hU : 1/(m:ℝ) ≤ 2*u := by unfold u; rwa [← mul_div_assoc]
  have hq : 0 ≤ p/2-1 := by linarith
  have he : (1/(m:ℝ))^(p/2-1) = (m:ℝ)^(1-p/2) := by
    rw [one_div, inv_rpow (by positivity), ← rpow_neg (by positivity), neg_sub]
  have hW : u^(p/2-1) = w^p := RosScale.weight hn' hp hw
  have l := rpow_le_rpow hu0 hL hq
  have r := rpow_le_rpow (by positivity) hU hq
  rw [mul_rpow (by norm_num) (by positivity), hW, he] at l
  rw [mul_rpow (by norm_num) hu0, hW, he] at r
  exact ⟨l,r⟩

theorem small {n : ℕ} {p w : ℝ} (hn : 0<n) (hp : 2<p) (hw : 0≤w)
    (hu : w ≤ (n:ℝ)^(-(1/2-1/p))) (x : Fin n → ℝ) :
    w^p * (∑ i, x i ^ 2)^(p/2) ≤ ∑ i, |x i|^p := by
  have hn' : 0 < (n:ℝ) := by positivity
  have hp' : 0 < p := by linarith
  have hw' := rpow_le_rpow hw hu hp'.le
  rw [← rpow_mul hn'.le, show -(1/2-1/p)*p = -(p/2-1) by field_simp; ring,
    rpow_neg hn'.le] at hw'
  refine (mul_le_mul_of_nonneg_right hw' (rpow_nonneg
    (Finset.sum_nonneg fun i _ => sq_nonneg (x i)) (p/2))).trans ?_
  rw [inv_mul_le_iff₀ (rpow_pos_of_pos hn' _)]
  have hh := Real.rpow_sum_le_const_mul_sum_rpow_of_nonneg Finset.univ
    (f := fun i => x i ^ 2) (by linarith : 1 ≤ p/2) (fun i _ => sq_nonneg _)
  have hi (i : Fin n) : (x i ^ 2)^(p/2) = |x i|^p := by
    rw [← sq_abs, ← Real.rpow_two, ← Real.rpow_mul (abs_nonneg _),
      show 2*(p/2) = p by ring]
  simpa only [Finset.card_univ, Fintype.card_fin, hi] using hh
#print axioms rounding
#print axioms weight_comparison
#print axioms small
end RosRound
