import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.MeanInequalities
import Mathlib.Algebra.GeomSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
open Finset

namespace RosKh
noncomputable section

variable {n : ℕ}
def term (x : Fin n → ℝ) (i : Fin n) (ε : Fin n → Bool) : ℝ :=
  if ε i then x i else -x i

def S (x : Fin n → ℝ) (ε : Fin n → Bool) : ℝ := ∑ i, term x i ε

def toggle (i : Fin n) (ε : Fin n → Bool) (j : Fin n) : Bool :=
  if j = i then !(ε j) else ε j

lemma twice (i : Fin n) (ε : Fin n → Bool) : toggle i (toggle i ε) = ε := by
  funext j
  by_cases h : j = i <;> simp [toggle, h]

def flip (i : Fin n) : Equiv.Perm (Fin n → Bool) :=
  ⟨toggle i, toggle i, twice i, twice i⟩

lemma neg_term (x : Fin n → ℝ) (i : Fin n) (ε : Fin n → Bool) :
    term x i (flip i ε) = -term x i ε := by
  cases he : ε i <;> simp [term, flip, toggle, he]

lemma diff (x : Fin n → ℝ) (i : Fin n) (ε : Fin n → Bool) :
    S x ε - S x (flip i ε) = 2 * term x i ε := by
  unfold S
  rw [← sum_sub_distrib, sum_eq_single i]
  · rw [neg_term]; ring
  · intro j _ h
    simp [term, flip, toggle, h]
  · simp

lemma geom (k : ℕ) (u v : ℝ) :
    (∑ i ∈ range (2*k+1), u^i * v^(2*k+1-1-i)) ≤
      ((2:ℝ)*k+1)*(u^(2*k)+v^(2*k)) := by
  have hl (i : ℕ) (hi : i ∈ range (2*k+1)) :
      u^i * v^(2*k+1-1-i) ≤ u^(2*k)+v^(2*k) := by
    have h := Nat.lt_succ_iff.mp (mem_range.mp hi)
    refine (le_abs_self _).trans ?_
    rw [abs_mul, abs_pow, abs_pow, Nat.add_sub_cancel]
    have h₁ := (even_two_mul k).pow_nonneg u
    have h₂ := (even_two_mul k).pow_nonneg v
    rcases le_total |u| |v| with hu | hv
    · refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hu i)
        (by positivity : 0 ≤ |v|^(2*k-i))).trans ?_
      rw [← pow_add, Nat.add_sub_of_le h, (even_two_mul k).pow_abs]
      exact le_add_of_nonneg_left h₁
    · refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hv (2*k-i))
        (by positivity : 0 ≤ |u|^i)).trans ?_
      rw [← pow_add, Nat.add_sub_of_le h, (even_two_mul k).pow_abs]
      exact le_add_of_nonneg_right h₂
  simpa [nsmul_eq_mul, mul_add] using sum_le_sum hl

lemma pair (k : ℕ) (x : Fin n → ℝ) (i : Fin n) (ε : Fin n → Bool) :
    term x i ε * S x ε^(2*k+1) + term x i (flip i ε)*S x (flip i ε)^(2*k+1) ≤
      2*(x i)^2*((2:ℝ)*k+1)*(S x ε^(2*k) + S x (flip i ε)^(2*k)) := by
  have ht : (term x i ε)^2 = (x i)^2 := by unfold term; split <;> ring
  rw [neg_term, neg_mul, ← sub_eq_add_neg, ← mul_sub, ← geom_sum₂_mul, diff]
  have h := mul_le_mul_of_nonneg_left (geom k (S x ε) (S x (flip i ε)))
    (by positivity : 0 ≤ 2*(term x i ε)^2)
  rw [ht] at h
  rw [← ht] at h ⊢
  linarith only [h]

lemma coordinate (k : ℕ) (x : Fin n → ℝ) (i : Fin n) :
    (∑ ε, term x i ε * S x ε^(2*k+1)) ≤
      2*(x i)^2*((2:ℝ)*k+1)*(∑ ε, S x ε^(2*k)) := by
  have h := sum_le_sum (s := univ) (fun ε _ => pair k x i ε)
  rw [sum_add_distrib, ← mul_sum, sum_add_distrib,
    Equiv.sum_comp (flip i) (fun ε => term x i ε * S x ε^(2*k+1)),
    Equiv.sum_comp (flip i) (fun ε => S x ε^(2*k))] at h
  linarith only [h]

lemma step (k : ℕ) (x : Fin n → ℝ) :
    (∑ ε, S x ε^(2*(k+1))) ≤
      (2*((2:ℝ)*k+1))*(∑ i, (x i)^2)*(∑ ε, S x ε^(2*k)) := by
  have he (ε) : S x ε^(2*(k+1)) = ∑ i, term x i ε * S x ε^(2*k+1) := by
    rw [← sum_mul, show 2*(k+1) = 2*k+1+1 by omega, pow_succ']
    rfl
  simp_rw [he]
  rw [sum_comm]
  refine (sum_le_sum (fun i _ => coordinate k x i)).trans_eq ?_
  rw [← sum_mul, ← sum_mul, ← mul_sum]
  ring

theorem even (k : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (x : Fin n → ℝ),
    (∑ ε : Fin n → Bool, (∑ i, (if ε i then x i else -x i))^(2*k)) ≤
      Fintype.card (Fin n → Bool)*C*(∑ i,x i^2)^k := by
  induction k with
  | zero =>
    refine ⟨1, zero_lt_one, ?_⟩
    intro n x
    simp
  | succ k ih =>
    obtain ⟨C,hC,h⟩ := ih
    refine ⟨2*((2:ℝ)*k+1)*C, by positivity, ?_⟩
    intro n x
    refine (step k x).trans ?_
    have hx : 0 ≤ ∑ i, (x i)^2 := sum_nonneg fun i _ => sq_nonneg _
    have h' : (∑ ε, S x ε^(2*k)) ≤ Fintype.card (Fin n → Bool)*C*(∑ i,x i^2)^k :=
      h n x
    refine (mul_le_mul_of_nonneg_left h' (by positivity :
      0 ≤ 2*((2:ℝ)*k+1)*(∑ i, (x i)^2))).trans_eq ?_
    ring
#print axioms even

open Real
lemma interpolate {Ω : Type} [Fintype Ω] [Nonempty Ω] (X : Ω → ℝ) (p : ℝ) (hp : 0 < p)
    (k : ℕ) (hk : p ≤ 2*(k:ℝ)) (C V : ℝ) (hc : 0 < C) (hv : 0 ≤ V)
    (h : (∑ ε, X ε^(2*k)) ≤ Fintype.card Ω*C*V^k) :
    (∑ ε, |X ε|^p) ≤ Fintype.card Ω*C^(p/(2*k))*V^(p/2) := by
  have hn : 0 < (Fintype.card Ω : ℝ) := by exact_mod_cast Fintype.card_pos
  have hkp := hp.trans_le hk
  have hk' : 0 < (k:ℝ) := by linarith
  have ht := Real.arith_mean_le_rpow_mean univ (fun _ : Ω => 1/(Fintype.card Ω : ℝ))
    (fun ε => |X ε|^p) (fun _ _ => by positivity)
    (by rw [sum_const, card_univ, nsmul_eq_mul, mul_div_cancel₀ _ hn.ne'])
    (fun ε _ => by positivity) (p := 2*(k:ℝ)/p) ((one_le_div hp).mpr hk)
  have he (ε : Ω) : (|X ε|^p)^(2*(k:ℝ)/p) = X ε^(2*k) := by
    rw [← rpow_mul (abs_nonneg _), mul_div_cancel₀ _ hp.ne',
      show 2*(k:ℝ) = ((2*k:ℕ):ℝ) by push_cast; rfl,
      rpow_natCast, (even_two_mul k).pow_abs]
  simp only [he, ← mul_sum, one_div_div] at ht
  rw [mul_assoc, ← div_le_iff₀' hn, div_eq_inv_mul, ← one_div]
  refine ht.trans ?_
  have h' : 1/(Fintype.card Ω : ℝ) * (∑ ε, X ε^(2*k)) ≤ C*V^k := by
    rw [one_div, inv_mul_le_iff₀ hn, ← mul_assoc]
    exact h
  have hv' : 0 ≤ (1:ℝ)/(Fintype.card Ω : ℝ) * (∑ ε, X ε^(2*k)) := mul_nonneg (by positivity) (sum_nonneg fun i _ => (even_two_mul k).pow_nonneg _)
  refine (rpow_le_rpow hv' h' (by positivity : 0 ≤ p/(2*k))).trans_eq ?_
  rw [mul_rpow hc.le (pow_nonneg hv _), ← rpow_natCast_mul hv]
  congr 2
  field_simp
  ring

theorem real (p : ℝ) (hp : 0 < p) : ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (x : Fin n → ℝ),
    (∑ ε : Fin n → Bool, |∑ i, (if ε i then x i else -x i)|^p) ≤
      Fintype.card (Fin n → Bool)*C*(∑ i,x i^2)^(p/2) := by
  let k := ⌈p/2⌉₊
  have hk : p ≤ 2*(k:ℝ) := by linarith [show p/2 ≤ (k:ℝ) from Nat.le_ceil _]
  obtain ⟨C,hc,h⟩ := even k
  refine ⟨C^(p/(2*k)), by positivity, ?_⟩
  intro n x
  exact interpolate (S x) p hp k hk C (∑ i, x i^2) hc
    (sum_nonneg fun i _ => sq_nonneg _) (h n x)

#print axioms real
end
end RosKh
