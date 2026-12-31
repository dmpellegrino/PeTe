import RosWeightedLargeMoment
open Finset
namespace RosWeighted
noncomputable section
variable {M J : ℕ} {l : Fin J → ℕ}

theorem truncated_weight_sum_le (p a : ℝ) (g : (j : Fin J) → Fin (l j) → ℝ)
    (hg : ∀ j x, 0 ≤ g j x) (w : Fin J → ℝ) (hw : ∀ j, 0 ≤ w j) :
    (∑ z : Sigma (fun j : Fin J => Fin (l j)), w z.1*truncPower p a g z.1 z.2) ≤
      ∑ j, w j*(∑ x, (g j x)^p) := by
  rw [Fintype.sum_sigma]
  apply sum_le_sum
  intro j hj
  rw [mul_sum]
  exact sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (truncPower_le p a g hg j x) (hw j)

/-- The integrated estimate, expressed using the original p-moments. -/
theorem large_rank_moment (p a d C : ℝ) (ha : 0 < a) (hC : 0 ≤ C)
    (q : (j : Fin J) → Fin M → Fin (l j))
    (g : (j : Fin J) → Fin (l j) → ℝ) (hg : ∀ j x, 0 ≤ g j x)
    (k : ℕ) (hk : 0 < k)
    (hV : powerMoment 2 g/a^2 ≤ (2*(k:ℝ))^(1-d))
    (hinc : ∀ A : (j : Fin J) → Finset (Fin (l j)),
      targetDensity A ≤ (2*(k:ℝ))^(1-d) →
      ((univ.filter fun s : Fin M => 2*k ≤
        (univ.filter fun j => q j s ∈ A j).card).card : ℝ) ≤
        C*((M:ℝ)*targetDensity A/(2*(k:ℝ))^(p+1) +
          (targetSize (tailTarget k A):ℝ)/(2*(k:ℝ)))) :
    (∑ s : Fin M, rankValue (fun j => truncPower p a g j (q j s)) (2*k)) ≤
      C*((M:ℝ)*powerMoment p g/(2*(k:ℝ))^(p+1) +
        (∑ j, if j.val < k then 0 else ∑ x, (g j x)^p)/(2*(k:ℝ))) := by
  let r : ℝ := 2*(k:ℝ)
  let w1 : Fin J → ℝ := fun j => C*M/r^(p+1)/(l j:ℝ)
  let w2 : Fin J → ℝ := fun j => if j.val < k then 0 else C/r
  have hr : 0 < r := by dsimp [r]; positivity
  have hrp : 0 < r^(p+1) := Real.rpow_pos_of_pos hr _
  have hw1 : ∀ j, 0 ≤ w1 j := by intro j; dsimp [w1]; positivity
  have hw2 : ∀ j, 0 ≤ w2 j := by intro j; dsimp [w2]; split <;> positivity
  have hi := large_rank_weighted p a d C ha hC q g hg k hk hV hinc
  have h1 := truncated_weight_sum_le p a g hg w1 hw1
  have h2 := truncated_weight_sum_le p a g hg w2 hw2
  refine hi.trans ((add_le_add h1 h2).trans_eq ?_)
  change (∑ j, w1 j*(∑ x, (g j x)^p)) + (∑ j, w2 j*(∑ x, (g j x)^p)) =
    C*((M:ℝ)*powerMoment p g/r^(p+1) +
        (∑ j, if j.val < k then 0 else ∑ x, (g j x)^p)/r)
  rw [mul_add,powerMoment]
  congr 1
  · rw [mul_sum,sum_div,mul_sum]
    apply sum_congr rfl
    intro j hj
    dsimp [w1]
    ring
  · rw [sum_div,mul_sum]
    apply sum_congr rfl
    intro j hj
    by_cases hjk : j.val < k <;> simp [w2,hjk] <;> ring

#print axioms large_rank_moment
end
end RosWeighted
