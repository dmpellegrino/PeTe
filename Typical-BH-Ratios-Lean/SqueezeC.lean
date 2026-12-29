import GrowthC

namespace TypicalBH
open Filter Real

theorem squeezeC {a ε : ℝ} (he : 0 < ε) :
    ∀ᶠ H : ℝ in atTop, ∀ p : ℝ,
      exp (-(a+ε/2)*H) ≤ p + exp (-(a+ε)*H) →
      p ≤ exp (-(a-ε/2)*H) + exp (-(a+ε)*H) →
      0 < p ∧ |log p / H + a| ≤ ε := by
  filter_upwards [eventually_gt_atTop (0:ℝ), eventually_ge_atTop (log 2 / (ε/2))] with H hH ht
  intro p hl hu
  have h2 : 2 ≤ exp (ε/2*H) := by
    rw [← log_le_iff_le_exp (by norm_num), mul_comm]
    exact (div_le_iff₀ (by positivity)).mp ht
  have gap (b : ℝ) : 2 * exp (-b*H) ≤ exp (-(b-ε/2)*H) := by
    refine (mul_le_mul_of_nonneg_right h2 (exp_pos _).le).trans_eq ?_
    rw [← exp_add]
    congr 1
    ring
  have l : exp (-(a+ε)*H) ≤ p := by
    have h := gap (a+ε)
    rw [show a+ε-ε/2 = a+ε/2 by ring] at h
    linarith
  have u : p ≤ exp (-(a-ε)*H) := by
    have h := gap (a-ε/2)
    rw [show a-ε/2-ε/2 = a-ε by ring] at h
    have h' : exp (-(a+ε)*H) ≤ exp (-(a-ε/2)*H) :=
      exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith) hH.le)
    linarith
  have hp := (exp_pos _).trans_le l
  refine ⟨hp, abs_le.mpr ⟨?_, ?_⟩⟩
  · rw [← sub_le_iff_le_add, le_div_iff₀ hH]
    linarith [(le_log_iff_exp_le hp).mpr l]
  · rw [← le_sub_iff_add_le, div_le_iff₀ hH]
    linarith [(log_le_iff_le_exp hp).mpr u]

#print axioms squeezeC
end TypicalBH
