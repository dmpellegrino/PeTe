import RosKh
import Mathlib.Analysis.SpecialFunctions.Exp
open Real Finset RosKh
namespace RosLow
variable {b : ℕ}
lemma second (x : Fin b → ℝ) (hx : (∑ i,x i^2)=1) :
    (∑ ε, S x ε ^ 2) = (Fintype.card (Fin b → Bool) : ℝ) := by
  have h (i : Fin b) : (∑ ε, term x i ε * S x ε) =
      (Fintype.card (Fin b → Bool) : ℝ) * (x i)^2 := by
    have e (ε : Fin b → Bool) :
        term x i ε * S x ε + term x i (flip i ε) * S x (flip i ε) = 2*(x i)^2 := by
      rw [neg_term,neg_mul,← sub_eq_add_neg,← mul_sub,diff]
      unfold term
      split <;> ring
    have z := sum_congr (s₁:=univ) rfl (fun ε _ => e ε)
    rw [sum_add_distrib,Equiv.sum_comp (flip i) (fun ε => term x i ε * S x ε),
      sum_const,card_univ,nsmul_eq_mul] at z
    linarith
  have he (ε : Fin b → Bool) : S x ε ^ 2 = ∑ i, term x i ε * S x ε := by
    rw [← sum_mul,sq]; rfl
  simp_rw [he]
  rw [sum_comm]
  simp_rw [h]
  rw [← mul_sum,hx,mul_one]

lemma expneg {u : ℝ} (hu : 0 ≤ u) : exp (-u) ≤ 1-u+u^2 := by
  rw [exp_neg, inv_le_iff_one_le_mul₀ (exp_pos _)]
  have h : 0 ≤ 1-u+u^2 := by nlinarith [sq_nonneg (u-1/2)]
  nlinarith [mul_le_mul_of_nonneg_right (add_one_le_exp u) h, pow_nonneg hu 3]

lemma low (x : Fin b → ℝ) (hx : (∑ i,x i^2)=1) :
    ∑ ε, exp ((1/48:ℝ)*(1/2 - S x ε^2)) ≤
    (Fintype.card (Fin b → Bool) : ℝ) * exp (-1/192) := by
  have h4 : ∑ ε, S x ε ^ 4 ≤ 6 * (Fintype.card (Fin b → Bool) : ℝ) := by
    have h := step 1 x
    norm_num [hx,second x hx] at h
    simpa using h
  have h0 (ε : Fin b → Bool) : exp (1/48*(1/2 - S x ε^2)) ≤
      exp (1/96)*(1-1/48*S x ε^2 + (1/48)^2*S x ε^4) := by
    rw [show (1:ℝ)/48*(1/2 - S x ε^2) = 1/96 + -(1/48*S x ε^2) by ring,exp_add]
    exact mul_le_mul_of_nonneg_left ((expneg (by positivity : 0 ≤ (1:ℝ)/48*S x ε^2)).trans_eq
      (by ring)) (exp_pos _).le
  have h := sum_le_sum (s:=univ) (fun ε _ => h0 ε)
  rw [← mul_sum,sum_add_distrib,sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,
    ← mul_sum, ← mul_sum,second x hx] at h
  apply h.trans
  rw [show (-1:ℝ)/192 = 1/96 + (-1/64) by norm_num,exp_add,mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
  apply le_trans _ (mul_le_mul_of_nonneg_left (add_one_le_exp _) (Nat.cast_nonneg _))
  linarith
#print axioms low
end RosLow
