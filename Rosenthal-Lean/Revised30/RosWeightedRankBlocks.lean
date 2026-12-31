import RosWeightedBlockSum
open Finset
namespace RosWeighted

/-- Partition a tail of a finite sequence into contiguous dyadic shells. -/
theorem dyadic_shells (f : ℕ → ℝ) (a N : ℕ) (ha : a ≤ N) :
    ∑ j ∈ Ico (2^a) (2^N), f j =
      ∑ b ∈ Ico a N, ∑ j ∈ Ico (2^b) (2^(b+1)), f j := by
  induction N, ha using Nat.le_induction with
  | base => simp
  | succ N hN ih =>
    rw [sum_Ico_succ_top (by omega : a ≤ N), ← ih]
    exact (sum_Ico_consecutive f (Nat.pow_le_pow_right (by norm_num) hN)
      (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ N))).symm

/-- Monotonicity gives the factor four in the preceding-shell budget. -/
theorem dyadic_block_budget (f : ℕ → ℝ) (hf : ∀ j, 0 ≤ f j)
    (hm : Antitone f) (N : ℕ) :
    ∑ e ∈ range (N+1), ((2:ℝ)^(e+1))*f (2^e) ≤
      4*∑ j ∈ range (2^N), f j := by
  induction N with
  | zero =>
    simp
    have h := hm (show 0 ≤ (1:ℕ) by omega)
    linarith [hf 0]
  | succ N ih =>
    rw [sum_range_succ]
    have hpow : 2^N ≤ 2^(N+1) := Nat.pow_le_pow_right (by norm_num) (Nat.le_succ _)
    rw [← sum_range_add_sum_Ico f hpow,mul_add]
    apply add_le_add ih
    have hcnt : ((Ico (2^N) (2^(N+1))).card:ℝ) = (2:ℝ)^N := by
      rw [Nat.card_Ico, pow_succ, Nat.mul_comm, two_mul, Nat.add_sub_cancel_left]
      norm_cast
    have h := sum_le_sum (s := Ico (2^N) (2^(N+1)))
      (f := fun _ => f (2^(N+1))) (g := f)
      (fun j hj => hm (mem_Ico.mp hj).2.le)
    rw [sum_const,nsmul_eq_mul,hcnt] at h
    have hm' := mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ)≤4)
    rw [show (2:ℝ)^(N+1+1) = 4*(2:ℝ)^N by rw [pow_succ,pow_succ]; ring]
    simpa only [mul_assoc] using hm'

/-- Shell lengths dominate every coordinate length in the shell. -/
theorem dyadic_shell_majorization (L P : ℕ → ℝ) (hP : ∀ j, 0 ≤ P j)
    (hL : Antitone L) (a N : ℕ) (ha : a ≤ N) :
    ∑ j ∈ Ico (2^a) (2^N), L j*P j ≤
      ∑ b ∈ Ico a N, L (2^b)*(∑ j ∈ Ico (2^b) (2^(b+1)), P j) := by
  rw [dyadic_shells (fun j => L j*P j) a N ha]
  apply sum_le_sum
  intro b hb
  rw [mul_sum]
  exact sum_le_sum (fun j hj => mul_le_mul_of_nonneg_right (hL (mem_Ico.mp hj).1) (hP j))

#print axioms dyadic_block_budget
#print axioms dyadic_shell_majorization
end RosWeighted
