import RosWeightedTailAssembly
open Finset
namespace RosWeighted
noncomputable section

def rosenthalGamma (p : ℝ) := (1/p+1/2)/2

theorem rosenthalGamma_bounds (p : ℝ) (hp : 2 < p) :
    0 < rosenthalGamma p ∧ 2*rosenthalGamma p < 1 ∧ 1 < p*rosenthalGamma p := by
  have hp0 : 0 < p := by linarith
  have h1 : 1/p < 1/2 := div_lt_div_of_pos_left one_pos (by norm_num) hp
  have h2 : 0 < 1/p := by positivity
  have h3 : p*(1/p) = 1 := by field_simp
  unfold rosenthalGamma
  constructor
  · linarith
  constructor
  · linarith
  · nlinarith only [hp,h3]

theorem terminal_scale (M : ℕ) (hM : 0 < M) (p : ℝ) (hp : 1 < p) :
    ∃ K : ℕ, (M:ℝ)*((2:ℝ)^K)^(1-p) < 1 := by
  have hq : (2:ℝ)^(1-p) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hM0 : (0:ℝ) < M := by exact_mod_cast hM
  obtain ⟨K,hK⟩ := exists_pow_lt_of_lt_one (show (0:ℝ) < 1/M by positivity) hq
  refine ⟨K,?_⟩
  have he : ((2:ℝ)^K)^(1-p) = ((2:ℝ)^(1-p))^K := by
    rw [← Real.rpow_natCast,← Real.rpow_mul (by norm_num : (0:ℝ)≤2),mul_comm (K:ℝ),
      Real.rpow_mul (by norm_num : (0:ℝ)≤2),Real.rpow_natCast]
  rw [he]
  have h := (lt_div_iff₀ hM0).mp hK
  linarith [mul_comm (M:ℝ) (((2:ℝ)^(1-p))^K)]

variable {X : Type} [Fintype X] [DecidableEq X] [Nonempty X]

theorem full_moment_from_tail (p H : ℝ) (hp : 0 ≤ p) (hH : 0 ≤ H)
    (T : X → ℝ) (hT : ∀ x, 0 ≤ T x) :
    moment p T ≤ H^p+tailMoment p H T := by
  unfold moment tailMoment
  have h : (∑ x, (T x)^p) ≤ ∑ x, (H^p + if H < T x then (T x)^p else 0) := by
    apply sum_le_sum
    intro x hx
    by_cases hh : H < T x
    · simp only [if_pos hh]
      exact le_add_of_nonneg_left (Real.rpow_nonneg hH _)
    · simp only [if_neg hh,add_zero]
      exact Real.rpow_le_rpow (hT x) (le_of_not_gt hh) hp
  refine (div_le_div_of_nonneg_right h (Nat.cast_nonneg _)).trans_eq ?_
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,add_div]
  have hc : (Fintype.card X:ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  field_simp <;> ring

#print axioms rosenthalGamma_bounds
#print axioms terminal_scale
#print axioms full_moment_from_tail
end
end RosWeighted
