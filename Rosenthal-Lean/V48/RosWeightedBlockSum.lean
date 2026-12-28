import RosWeightedBlockHolder
import Mathlib.Analysis.MeanInequalitiesPow
open Finset
namespace RosWeighted

theorem sum_rpow_subadd {I : Type} (S : Finset I) (f : I → ℝ)
    (hf : ∀ i, 0 ≤ f i) (a : ℝ) (ha : 0 ≤ a) (ha1 : a ≤ 1) (ha0 : 0 < a) :
    (∑ i ∈ S, f i)^a ≤ ∑ i ∈ S, (f i)^a := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [Real.zero_rpow ha0.ne']
  | insert i S hi ih =>
    rw [sum_insert hi,sum_insert hi]
    exact (Real.rpow_add_le_add_rpow (hf i) (sum_nonneg fun j _ => hf j) ha ha1).trans
      (add_le_add_left ih _)

/-- The tail-block summation: reverse the triangular sum and use the
geometric prefix estimate. -/
theorem dyadic_tail_blocks (N : ℕ) (p : ℝ) (hp : 1 < p)
    (B : ℕ → ℝ) (hB : ∀ e, 0 ≤ B e) :
    ∑ a ∈ range N, ((2:ℝ)^(a+1))^(1/(p/(p-1))) *
        (∑ b ∈ (range N).filter (fun b => a ≤ b), B b)^(1/p) ≤
      (1/(1-(2:ℝ)^(-(1/(p/(p-1)))))) *
        ∑ b ∈ range N, ((2:ℝ)^(b+1))^(1/(p/(p-1)))*(B b)^(1/p) := by
  classical
  let α := 1/(p/(p-1))
  let β := 1/p
  let w := fun a : ℕ => ((2:ℝ)^(a+1))^α
  let K := 1/(1-(2:ℝ)^(-α))
  have hp0 : 0 < p := by linarith
  have hα : 0 < α := div_pos one_pos (div_pos hp0 (by linarith))
  have hβ : 0 < β := by dsimp [β]; positivity
  have hβ1 : β ≤ 1 := (div_le_iff₀ hp0).mpr (by nlinarith)
  have hw : ∀ a, 0 ≤ w a := fun _ => Real.rpow_nonneg (by positivity) _
  have hpow : (2:ℝ)^(-α) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hK : 0 ≤ K := one_div_nonneg.mpr (sub_nonneg.mpr hpow.le)
  have hg (b : ℕ) : ∑ a ∈ range (b+1), w a ≤ K*w b := by
    have h := dyadic_positive_prefix α hα b
    have he (a : ℕ) : w a = (2:ℝ)^α*((2:ℝ)^a)^α := by
      dsimp [w]
      rw [pow_succ,Real.mul_rpow (by positivity) (by norm_num : (0:ℝ)≤2),mul_comm]
    simp_rw [he]
    rw [← mul_sum]
    calc
      _ ≤ (2:ℝ)^α*(((2:ℝ)^b)^α/(1-(2:ℝ)^(-α))) :=
        mul_le_mul_of_nonneg_left h (by positivity)
      _ = _ := by dsimp [K]; ring
  change (∑ a ∈ range N,w a*(∑ b ∈ (range N).filter (fun b => a ≤ b), B b)^β) ≤
    K*(∑ b ∈ range N,w b*(B b)^β)
  calc
    _ ≤ ∑ a ∈ range N, w a*∑ b ∈ (range N).filter (fun b => a ≤ b), (B b)^β := by
      apply sum_le_sum
      intro a ha
      exact mul_le_mul_of_nonneg_left (sum_rpow_subadd _ B hB β hβ.le hβ1 hβ) (hw a)
    _ = ∑ b ∈ range N, ∑ a ∈ (range N).filter (fun a => a ≤ b), w a*(B b)^β := by
      simp_rw [mul_sum,sum_filter]
      rw [sum_comm]
    _ ≤ ∑ b ∈ range N, K*(w b*(B b)^β) := by
      apply sum_le_sum
      intro b hb
      have he : (range N).filter (fun a => a ≤ b) = range (b+1) := by
        ext a
        simp only [mem_filter,mem_range]
        have hb' := mem_range.mp hb
        omega
      rw [he,← sum_mul]
      exact (mul_le_mul_of_nonneg_right (hg b) (Real.rpow_nonneg (hB b) β)).trans_eq (by ring)
    _ = _ := (mul_sum _ _ _).symm

#print axioms dyadic_tail_blocks
end RosWeighted
