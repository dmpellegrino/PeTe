import RosWeightedRoundingCount
import RosWeightedDyadicSums
open Finset
namespace RosWeighted
noncomputable section

theorem power_shell (K : ℕ) (hK : 0 < K) (s : ℝ) (hs : s < 0) :
    ∑ j ∈ Ico K (2*K), (j:ℝ)^s ≤ (K:ℝ)^(s+1) := by
  have hk : (0:ℝ) < K := by exact_mod_cast hK
  calc
    _ ≤ ∑ j ∈ Ico K (2*K), (K:ℝ)^s :=
      sum_le_sum fun j hj => Real.rpow_le_rpow_of_nonpos hk
        (by exact_mod_cast (mem_Ico.mp hj).1) hs.le
    _ = _ := by
      rw [sum_const,nsmul_eq_mul,Nat.card_Ico, two_mul,Nat.add_sub_cancel_left,
        Real.rpow_add_one (ne_of_gt hk)]
      ring

theorem scaled_power_tail (R : ℕ) (hR : 0 < R) (s : ℝ) (hs : s < -1) (N : ℕ) :
    ∑ j ∈ Ico R (R*2^N), (j:ℝ)^s ≤
      (R:ℝ)^(s+1)/(1-(2:ℝ)^(s+1)) := by
  have hq : 0 ≤ (2:ℝ)^(s+1) := Real.rpow_nonneg (by norm_num) _
  have hq1 : (2:ℝ)^(s+1) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hsum : ∑ j ∈ Ico R (R*2^N), (j:ℝ)^s ≤
      (R:ℝ)^(s+1) * (∑ b ∈ range N, ((2:ℝ)^(s+1))^b) := by
    induction N with
    | zero => simp
    | succ N ih =>
      have h1 : R ≤ R*2^N := by
        simpa using Nat.mul_le_mul_left R (Nat.one_le_pow N 2 (by decide))
      have h2 : R*2^N ≤ R*2^(N+1) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ _))
      rw [← sum_Ico_consecutive (fun j : ℕ => (j:ℝ)^s) h1 h2, sum_range_succ,mul_add]
      apply add_le_add ih
      rw [show R*2^(N+1) = 2*(R*2^N) by rw [pow_succ]; ring]
      have hh := power_shell (R*2^N) (by positivity) s (by linarith)
      refine hh.trans_eq ?_
      rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,Real.mul_rpow (by positivity) (by positivity)]
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0:ℝ)≤2),mul_comm (N:ℝ),
        Real.rpow_mul (by norm_num : (0:ℝ)≤2), Real.rpow_natCast]
  exact hsum.trans (by
    simpa only [div_eq_mul_inv,one_mul] using
      mul_le_mul_of_nonneg_left (geom_sum_uniform hq hq1 N) (Real.rpow_nonneg (by positivity : (0:ℝ) ≤ R) _))

/-- The log of the number of complex codes at one list, in power form.
    The arbitrary epsilon permits a summable shell estimate for p>2. -/
theorem rounding_log_power (B R j eps : ℝ) (hB : 0 < B) (hR : 0 < R)
    (hj : R ≤ j) (heps : 0 < eps) :
    Real.log ((roundingPairAlphabet (B*(R/j)^2) B).card:ℝ) ≤
      (4+4/eps)*(j/R)^eps := by
  have h := rounding_mesh_log_card B R j hB hR hj
  have hr : 1 ≤ j/R := (le_div_iff₀ hR).mpr (by simpa)
  have hp : 1 ≤ (j/R)^eps := Real.one_le_rpow hr heps.le
  have hl := Real.log_le_rpow_div (by linarith : 0 ≤ j/R) heps
  have h3 := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<3)
  calc
    _ ≤ 4+4*((j/R)^eps/eps) := by linarith
    _ ≤ _ := by
      have hh : 4 ≤ 4*(j/R)^eps := by linarith
      linarith [show (4+4/eps)*(j/R)^eps = 4*(j/R)^eps + 4*((j/R)^eps/eps) by ring]

#print axioms scaled_power_tail
#print axioms rounding_log_power
end
end RosWeighted
