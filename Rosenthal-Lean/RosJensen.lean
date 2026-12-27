import Mathlib.Analysis.MeanInequalities
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
namespace RosJensen
open Real Finset

lemma lower {N : ℕ} {p : ℝ} (hp : 2 < p) (hn : 0 < N) (x : Fin N → ℝ)
    (h : (N:ℝ)/2 ≤ ∑ i, x i ^ 2) :
    1 ≤ ((2:ℝ)^(p/2)/N) * ∑ i, |x i|^p := by
  have hn' : 0 < (N:ℝ) := by positivity
  have hs := rpow_sum_le_const_mul_sum_rpow_of_nonneg univ (f := fun i => x i ^ 2)
    (by linarith : 1 ≤ p/2) (fun i _ => sq_nonneg _)
  have he (i : Fin N) : (x i ^ 2)^(p/2) = |x i|^p := by
    rw [← sq_abs, ← rpow_two, ← rpow_mul (abs_nonneg _), show 2*(p/2) = p by ring]
  simp only [card_univ, Fintype.card_fin, he] at hs
  have hh := (rpow_le_rpow (by positivity) h (by linarith : 0 ≤ p/2)).trans hs
  rw [div_rpow hn'.le (by norm_num), rpow_sub_one hn'.ne',
    div_le_iff₀ (by positivity)] at hh
  apply le_of_mul_le_mul_left _ (rpow_pos_of_pos hn' (p/2))
  rw [mul_one]
  refine hh.trans_eq ?_
  ring

#print axioms lower
end RosJensen
