module
public import APSS_MatrixThresholdsSmall
public import APSS_MatrixThresholdsLarge

public section
open scoped BigOperators
namespace APSS

/-- V68, Lemma thresholds (in power-sum form). The bound is chosen before
either matrix dimension and before the operator. This proves the entire
range 1 ≤ q < min(p,2), with finite p, and includes the endpoint q=1. -/
theorem uniform_matrix_thresholds (p q : ℝ) (hq : 1 ≤ q)
    (hqp : q < p) (hq2 : q < 2) :
    ∃ B : ℝ, 0 ≤ B ∧
    ∀ (m n : ℕ) (A : Fin m → Fin n → ℝ),
      (∀ x : Fin n → ℝ,
        (∑ i, |∑ j, A i j*x j|^q) ≤ (∑ j, |x j|^p)^(q/p)) →
      ∃ t : Fin m → ℝ, (∀ i, 0 ≤ t i) ∧
        (∑ i, (t i)^q) ≤ B ∧
        ∀ x : Fin n → ℝ, (∑ j, |x j|^p) ≤ 1 →
          (∑ i, max (|∑ j, A i j*x j|^q-(t i)^q) 0) ≤ 1/4 := by
  have hp0 : 0 < p := by linarith
  by_cases hp2 : p ≤ 2
  · obtain ⟨N,hN,hs⟩ := sublinear_stopping_index 1 (q/p) (1/4)
      (by norm_num) (by positivity) ((div_lt_iff₀ hp0).2 (by simpa using hqp)) (by norm_num)
    have hs' : (N : ℝ)^(q/p) < (N : ℝ)/4 := by
      simpa only [one_mul,div_eq_mul_inv] using hs
    refine ⟨(N : ℝ)^(q/p), by positivity, ?_⟩
    intro m n A hV
    exact matrix_thresholds_small_at_N A p q hq hqp hp2 hV N hs'
  · obtain ⟨k,hk⟩ := exists_nat_gt p
    let C : ℝ := 2*(k.factorial : ℝ)*Real.exp (1/2)
    have hC : 0 ≤ C := by dsimp [C]; positivity
    obtain ⟨N,hN,hs⟩ := sublinear_stopping_index (C^(q/p)) (q/2) (1/4)
      (Real.rpow_nonneg hC _) (by positivity) (by linarith) (by norm_num)
    have hs' : C^(q/p)*(N : ℝ)^(q/2) < (N : ℝ)/4 := by
      simpa only [div_eq_mul_inv, one_mul] using hs
    refine ⟨C^(q/p)*(N : ℝ)^(q/2), by positivity, ?_⟩
    intro m n A hV
    exact matrix_thresholds_large_at_N A p q hq hq2 (le_of_not_ge hp2) k hk.le hV N hs'

#print axioms uniform_matrix_thresholds
end APSS
