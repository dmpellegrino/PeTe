import ConstantExtension
import OptimalAttainmentExtension

namespace CyclicBH

/-- The improved numerical majorant also bounds the optimal uniform constant. -/
theorem optimalUniformBH_le_improved (q : ℕ) [NeZero q] {d : ℕ} (hd : 0 < d) :
    optimalUniformBH q d ≤ boundImproved q q d := by
  apply csInf_le
  · exact ⟨1, fun _ h => admissibleUniformBH_ge_one q hd h⟩
  · exact ⟨by unfold boundImproved; positivity, fun n => allDegreesImproved q n d hd⟩

/-- The revised explicit majorant is strictly smaller in every positive degree. -/
theorem boundImproved_lt_bound (q k : ℕ) {d : ℕ} (hd : 0 < d) :
    boundImproved q k d < bound q k d := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hlog : 0 ≤ Real.log ((q : ℝ) + 2) :=
    Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) q])
  have hR : 0 < Real.sqrt ((d : ℝ) * Real.log (2 * (d : ℝ) + 1)) :=
    Real.sqrt_pos.2 (mul_pos hd' (Real.log_pos (by linarith)))
  unfold boundImproved bound
  apply mul_lt_mul_of_pos_right _ (by positivity)
  apply Real.exp_lt_exp.mpr
  exact mul_lt_mul_of_pos_right (by linarith) hR

end CyclicBH

#print axioms CyclicBH.optimalUniformBH_le_improved
#print axioms CyclicBH.boundImproved_lt_bound
