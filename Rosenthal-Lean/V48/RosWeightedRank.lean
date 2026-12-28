import RosWeightedDyadic
open Finset
namespace RosWeighted
noncomputable section

/-- Rank decay l_j ≤ M j^{1-p} (using one-based ranks) from the
sampling budget. This is the key counting bound for rounding small entries. -/
theorem rank_length_decay {p M c : ℝ} (hp : 2 < p) (hM : 0 < M) (hc : 0 ≤ c) (hc1 : c ≤ 1)
    {J : ℕ} (l : Fin J → ℝ) (hl : ∀ j, 0 ≤ l j) (hm : Antitone l)
    (hbudget : ∑ j, (l j/M)^(1/(p-1)) ≤ c) (j : Fin J) :
    l j ≤ M*((j.val+1:ℕ):ℝ)^(1-p) := by
  let r : ℝ := (j.val+1:ℕ)
  have hr : 0 < r := by dsimp [r]; positivity
  have hp1 : 0 < p-1 := by linarith
  have h := (rank_budget hp hM hc l hl hm hbudget j).trans hc1
  change r*(l j/M)^(1/(p-1)) ≤ 1 at h
  have h' : (l j/M)^(1/(p-1)) ≤ 1/r := by
    apply (le_div_iff₀ hr).2
    simpa [mul_comm] using h
  have he := Real.rpow_le_rpow (Real.rpow_nonneg (div_nonneg (hl j) hM.le) _) h' hp1.le
  rw [← Real.rpow_mul (div_nonneg (hl j) hM.le),
    show 1/(p-1)*(p-1)=1 by rw [one_div, inv_mul_cancel₀ hp1.ne'], Real.rpow_one,
    one_div, Real.inv_rpow hr.le, ← Real.rpow_neg hr.le,
    show -(p-1)=1-p by ring] at he
  have hh := (div_le_iff₀ hM).mp he
  simpa [r,mul_comm] using hh

#print axioms rank_length_decay
end
end RosWeighted
