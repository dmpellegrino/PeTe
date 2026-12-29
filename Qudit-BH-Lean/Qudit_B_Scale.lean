import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic
namespace QuditScale
noncomputable section
def factor (K n : ℕ) := Real.sqrt ((K:ℝ)/(n+n))

theorem correction {K n : ℕ} (hn : 0 < n) (hl : n+n ≤ K) (hu : K ≤ 3*n) :
    0 < factor K n ∧ factor K n ≤ 2 ∧ (factor K n)^2 / K = 1 / ((n:ℝ)+n) := by
  have hk : 0 < K := by omega
  have hu' : (K:ℝ) ≤ 3 * (n:ℝ) := by exact_mod_cast hu
  unfold factor
  refine ⟨by positivity, Real.sqrt_le_iff.mpr ⟨by norm_num, ?_⟩, ?_⟩
  · rw [div_le_iff₀ (by positivity)]
    linarith [show (0:ℝ) < n by exact_mod_cast hn]
  · rw [Real.sq_sqrt (by positivity)]
    field_simp
    exact mul_comm _ _

theorem scaled_bound {K n q : ℕ} (hn : 0 < n) (hl : n+n ≤ K) (hu : K ≤ 3*n)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (v : Fin q → E)
    (hb : ∀ t : Fin q → ℝ, ‖∑ i, t i • v i‖ ≤ 64 * Real.sqrt (∑ i, t i^2))
    (t : Fin q → ℝ) :
    ‖∑ i, t i • (factor K n • v i)‖ ≤ 128 * Real.sqrt (∑ i, t i^2) := by
  obtain ⟨hp,hf,_⟩ := correction hn hl hu
  simp_rw [smul_comm (t _) (factor K n),← Finset.smul_sum]
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos hp]
  exact (mul_le_mul hf (hb t) (norm_nonneg _) (by norm_num)).trans_eq (by ring)
#print axioms correction
#print axioms scaled_bound
end
end QuditScale
