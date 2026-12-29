import SupportMoments
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

namespace TypicalBH
open Finset

theorem chordMetric (u v : ℝ) :
    ‖Complex.exp (u * Complex.I) - Complex.exp (v * Complex.I)‖ ≤ |u-v| := by
  have eq : Complex.exp (u * Complex.I) - Complex.exp (v * Complex.I) =
      (Complex.exp (Complex.I * ↑(u-v)) - 1) * Complex.exp (v * Complex.I) := by
    rw [sub_mul, one_mul, ← Complex.exp_add, Complex.ofReal_sub]
    congr 2
    ring
  rw [eq, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
  exact Real.norm_exp_I_mul_ofReal_sub_one_le

theorem phaseMetric (m n : ℕ) (x : Fin n → ℝ) :
    (∑ a : ↥(full m n), (∑ j, ((a.val j:ℝ)-(m:ℝ)/n)*x j)^2) / (full m n).card ≤
      (m:ℝ)*(m+n)/(n*(n+1):ℝ) * ∑ j, (x j)^2 := by
  let C := (m:ℝ)*(m+n)/(n*(n+1):ℝ)
  let D := fun (a : Fin n → ℕ) (j : Fin n) => (a j:ℝ) - (m:ℝ)/n
  let N := ((full m n).card : ℝ)
  have expand (a : Fin n → ℕ) : (∑ j, D a j * x j)^2 =
      ∑ i, ∑ j, D a i * D a j * (x i * x j) := by
    rw [sq, sum_mul]
    apply sum_congr rfl
    intro i _
    rw [mul_sum]
    apply sum_congr rfl
    intros
    ring
  have sec (i j : Fin n) :
      (∑ a ∈ full m n, D a i * D a j * (x i * x j)) / N =
      C * (((if i = j then 1 else 0) * x i * x j) - (1/(n:ℝ)) * (x i * x j)) := by
    rw [← sum_mul, mul_div_right_comm]
    change ((∑ a ∈ full m n, D a i * D a j) / N) * _ = _
    have h : (∑ a ∈ full m n, D a i * D a j) / N =
        C * ((if i = j then 1 else 0) - 1/(n:ℝ)) := supportCovariance m i j
    rw [h]
    ring
  change (∑ a : ↥(full m n), (∑ j, D a.val j * x j)^2) / N ≤ C * _
  rw [sum_coe_sort (full m n) (fun a => (∑ j, D a j * x j)^2)]
  simp_rw [expand]
  rw [sum_comm, sum_div]
  have row (i : Fin n) :
      (∑ a ∈ full m n, ∑ j, D a i * D a j * (x i * x j)) / N =
      C * (x i ^ 2 - 1/(n:ℝ) * (x i * ∑ j, x j)) := by
    rw [sum_comm, sum_div]
    simp_rw [sec]
    rw [← mul_sum, sum_sub_distrib, ← mul_sum, ← mul_sum]
    simp [ite_mul, sq]
  simp_rw [row]
  rw [← mul_sum, sum_sub_distrib, ← mul_sum, ← sum_mul]
  exact mul_le_mul_of_nonneg_left (sub_le_self _ (mul_nonneg (by positivity)
    (mul_self_nonneg _))) (by unfold C; positivity)

#print axioms chordMetric
#print axioms phaseMetric
end TypicalBH

