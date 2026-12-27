import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
open Finset
namespace RosBinom

/-- The binomial estimate in the counting argument of Lemma 2.1. -/
theorem choose_le (N s : ℕ) (hN : 0 < N) (hs : 0 < s) :
    (Nat.choose N s : ℝ) ≤ (Real.exp 1 * N / s)^s := by
  by_cases h : s ≤ N
  · have hN' : (N : ℝ) ≠ 0 := by positivity
    have hx : 0 < (s : ℝ) / N := by positivity
    apply le_of_mul_le_mul_left _ (pow_pos hx s)
    calc
      _ ≤ ((s : ℝ) / N + 1)^N := by
        rw [add_pow]
        simpa only [one_pow, mul_one] using
          (single_le_sum (f := fun m => ((s : ℝ) / N)^m * (1 : ℝ)^(N-m) * N.choose m)
            (fun _ _ => by positivity) (mem_range.mpr (Nat.lt_succ_of_le h)))
      _ ≤ (Real.exp ((s : ℝ) / N))^N :=
        pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp _) N
      _ = Real.exp s := by rw [← Real.exp_nat_mul, mul_div_cancel₀ _ hN']
      _ = (Real.exp 1)^s := by rw [← Real.exp_nat_mul, mul_one]
      _ = ((s : ℝ) / N)^s * (Real.exp 1 * N / s)^s := by
        rw [← mul_pow]
        congr 1
        field_simp
        ring
  · rw [Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge h), Nat.cast_zero]
    positivity

#print axioms choose_le
end RosBinom
