import Mathlib.Data.Real.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace TypicalBH
open Finset
private noncomputable def massC (N : ℕ) (r : ℝ) (k : ℕ) :=
  r^k * (1-r)^(N-k) * (N.choose k : ℝ)

private lemma massSumC (N : ℕ) (r : ℝ) :
    ∑ k ∈ range (N+1), massC N r k = 1 := by
  unfold massC
  rw [← add_pow, show r+(1-r)=1 by ring, one_pow]

private lemma massMeanC (N : ℕ) (r : ℝ) :
    ∑ k ∈ range (N+1), (k:ℝ) * massC N r k = N*r := by
  cases N with
  | zero => simp
  | succ N =>
    rw [sum_range_succ', Nat.cast_zero, zero_mul, add_zero]
    calc
      _ = ∑ k ∈ range (N+1), ((N.succ:ℝ)*r) * massC N r k := by
        apply sum_congr rfl
        intro k _
        have h := congrArg (Nat.cast : ℕ → ℝ) (Nat.add_one_mul_choose_eq N k)
        simp only [Nat.cast_mul] at h
        unfold massC
        rw [Nat.succ_sub_succ_eq_sub, pow_succ]
        rw [show (N.succ:ℝ) * r * (r^k * (1-r)^(N-k) * (N.choose k:ℝ)) =
          r^k * r * (1-r)^(N-k) * ((N.succ:ℝ)*(N.choose k:ℝ)) by ring]
        rw [h]; ring
      _ = _ := by rw [← mul_sum, massSumC, mul_one]

private lemma massMaxC (m n : ℕ) (hn : 1 ≤ n) (r : ℝ)
    (hr : 0 ≤ r) (hr' : 0 < 1-r) (he : ((m:ℝ)+n)*r = m)
    (k : ℕ) (hk : k ≤ m+n) : massC (m+n) r k ≤ massC (m+n) r m := by
  let f := massC (m+n) r
  have hp (i : ℕ) : 0 ≤ f i := by unfold f massC; positivity
  have step (i : ℕ) (hi : i < m+n) :
      f (i+1) * ((i+1:ℝ)*(1-r)) = f i * (((m:ℝ)+n-i)*r) := by
    have h := congrArg (Nat.cast : ℕ → ℝ) (Nat.choose_succ_right_eq (m+n) i)
    simp only [Nat.cast_mul, Nat.cast_sub hi.le, Nat.cast_add, Nat.cast_one] at h
    unfold f massC
    rw [pow_succ r i, show m+n-i = m+n-(i+1)+1 by omega, pow_succ (1-r)]
    have hh := congrArg (fun t : ℝ => r^i * r * (1-r)^(m+n-(i+1)) * (1-r) * t) h
    linarith only [hh]
  rcases le_total k m with h | h
  · suffices ∀ j, k ≤ j → j ≤ m → f k ≤ f j from this m h le_rfl
    intro j hj
    induction j, hj using Nat.le_induction with
    | base => exact fun _ => le_rfl
    | succ j hj ih =>
      intro hjm
      refine (ih (by omega)).trans ?_
      apply le_of_mul_le_mul_right _ (by positivity : 0 < ((j:ℝ)+1)*(1-r))
      rw [step j (by omega)]
      apply mul_le_mul_of_nonneg_left _ (hp j)
      have hj' : (j:ℝ)+1 ≤ m := by exact_mod_cast hjm
      linarith
  · change f k ≤ f m
    induction k, h using Nat.le_induction with
    | base => exact le_rfl
    | succ j hj ih =>
      refine le_trans ?_ (ih (by omega))
      apply le_of_mul_le_mul_right _ (by positivity : 0 < ((j:ℝ)+1)*(1-r))
      rw [step j (by omega)]
      apply mul_le_mul_of_nonneg_left _ (hp j)
      have hj' : (m:ℝ) ≤ j := by exact_mod_cast hj
      linarith

theorem modeC (m n : ℕ) (hm : 1 ≤ m) (hn : 1 ≤ n) :
    let r := (m:ℝ)/(m+n)
    1 ≤ 4*((m:ℝ)+1)^2 * (Nat.choose (m+n-1) m : ℝ)*r^m*(1-r)^n := by
  intro r
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hp : 0 < (m:ℝ)+n := by linarith
  have hr : 0 ≤ r := by unfold r; positivity
  have hr' : 0 < 1-r := sub_pos.mpr ((div_lt_one hp).mpr (by linarith))
  have he : ((m:ℝ)+n)*r = m := mul_div_cancel₀ _ hp.ne'
  let f := massC (m+n) r
  let S := range (m+n+1)
  have hf (k : ℕ) : 0 ≤ f k := by unfold f massC; positivity
  have hw : ∑ k ∈ S, ((2*(m:ℝ)-k) * f k) = m := by
    simp only [sub_mul, sum_sub_distrib, ← mul_sum, f, S, massSumC, massMeanC,
      Nat.cast_add, he]
    ring
  have hb : (m:ℝ) ≤ (2*m+1:ℝ)*(2*m*f m) := by
    conv_lhs => rw [← hw]
    calc
      _ ≤ ∑ k ∈ S, if k < 2*m+1 then 2*(m:ℝ)*f m else 0 := by
        apply sum_le_sum
        intro k hk
        split
        · exact mul_le_mul (by simp) (massMaxC m n hn r hr hr' he k
            (Nat.le_of_lt_succ (mem_range.mp hk))) (hf _) (by positivity)
        · have h : (2:ℝ)*m ≤ k := by exact_mod_cast (show 2*m ≤ k by omega)
          exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) (hf _)
      _ ≤ _ := by
        rw [← sum_filter, sum_const, nsmul_eq_mul]
        apply mul_le_mul_of_nonneg_right _ (mul_nonneg (by positivity) (hf _))
        have h : (S.filter (fun i => i < 2*m+1)).card ≤ 2*m+1 := by
          simpa using card_le_card (show S.filter (fun i => i < 2*m+1) ⊆
            range (2*m+1) from fun i hi => mem_range.mpr (mem_filter.mp hi).2)
        exact_mod_cast h
  have h1 : 1 ≤ 4*((m:ℝ)+1)*f m := by
    apply le_of_mul_le_mul_left _ (by linarith : (0:ℝ) < m)
    nlinarith only [hb, mul_nonneg (Nat.cast_nonneg (α := ℝ) m) (hf m)]
  have hc : ((m+n).choose m : ℝ) ≤ ((m:ℝ)+1)*((m+n-1).choose m:ℝ) := by
    have h := Nat.choose_mul_succ_eq (m+n-1) m
    rw [show m+n-1+1 = m+n by omega, show m+n-m = n by omega] at h
    have heq := congrArg (Nat.cast : ℕ → ℝ) h
    simp only [Nat.cast_mul, Nat.cast_add] at heq
    apply le_of_mul_le_mul_right _ (by linarith : (0:ℝ) < n)
    rw [← heq]
    have hnm : (m:ℝ)+n ≤ ((m:ℝ)+1)*n := by nlinarith
    linarith only [mul_le_mul_of_nonneg_left hnm (Nat.cast_nonneg (α := ℝ) ((m+n-1).choose m))]
  refine h1.trans ?_
  unfold f massC
  rw [show m+n-m = n by omega]
  linarith only [mul_le_mul_of_nonneg_left hc (show 0 ≤ 4*((m:ℝ)+1)*r^m*(1-r)^n by positivity)]

#print axioms modeC
end TypicalBH
