import BinaryPottsV11
import SharpRecurrenceV11

namespace CyclicBH
open Filter Topology

/-- Theorem A, binary case: the leading constant 2 and the stated logarithmic remainder
are now unconditional. -/
theorem binaryTheoremA :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ d : ℕ in Filter.atTop,
      optimalUniformBH 2 d ≤
        Real.exp (2*Real.sqrt (d*Real.log d) +
          K*Real.sqrt (d/Real.log d)*Real.log (Real.log d)) := by
  have hc (n m : ℕ) (hm : 2 ≤ m) :
      RealPottsHC 2 n (2*(m:ℝ)/(m+1))
        ((2*(m:ℝ)/(m+1)-1)^(gammaPotts 2)) := by
    have hm2 : (2:ℝ) ≤ m := by exact_mod_cast hm
    have hp : 1 < 2*(m:ℝ)/(m+1) := by rw [lt_div_iff₀ (by positivity)]; linarith
    have hp2 : 2*(m:ℝ)/(m+1) ≤ 2 := by rw [div_le_iff₀ (by positivity)]; linarith
    exact binaryPottsHC n _ hp hp2
  have H := optimalUniformBH_sharp_from_PottsHC 2 (by decide) hc
  have he : 2*Real.sqrt (2*gammaPotts 2) = 2 := by norm_num [gammaPotts]
  rwa [he] at H

end CyclicBH
#print axioms CyclicBH.binaryTheoremA
