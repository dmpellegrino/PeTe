import OptimalAsymptoticExtension

/-! The infimum defining the optimal uniform constant is admissible. -/

namespace CyclicBH
open Finset

theorem optimalUniformBH_admissible (q : ℕ) [NeZero q] {d : ℕ} (hd : 0 < d) :
    optimalUniformBH q d ∈ admissibleUniformBH q d := by
  refine ⟨by linarith [(optimalUniformBH_bounds q hd).1], ?_⟩
  intro n a hs M hM hf
  let p := 2 * (d : ℝ) / (d+1)
  let S := ∑ i, ‖a i‖ ^ p
  let C := S ^ p⁻¹ / M
  have hp : 0 < p := by unfold p; positivity
  have hS : 0 ≤ S := by unfold S; positivity
  have hC (B : ℝ) (hB : B ∈ admissibleUniformBH q d) : C ≤ B := by
    apply (div_le_iff₀ hM).2
    have H : S ≤ (B*M) ^ p := hB.2 n a hs M hM hf
    have H' := Real.rpow_le_rpow hS H (inv_pos.mpr hp).le
    rw [Real.rpow_rpow_inv (mul_nonneg hB.1 hM.le) hp.ne'] at H'
    exact H'
  have hi : C ≤ optimalUniformBH q d :=
    le_csInf ⟨_, bound_mem_admissibleUniformBH q hd⟩ hC
  have H : S ^ p⁻¹ ≤ optimalUniformBH q d * M := (div_le_iff₀ hM).mp hi
  have H' := Real.rpow_le_rpow (Real.rpow_nonneg hS _) H hp.le
  rw [← Real.rpow_mul hS, inv_mul_cancel₀ hp.ne', Real.rpow_one] at H'
  exact H'

end CyclicBH

#print axioms CyclicBH.optimalUniformBH_admissible
