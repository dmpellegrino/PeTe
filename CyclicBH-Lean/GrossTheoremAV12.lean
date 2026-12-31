import GrossV12

namespace CyclicBH
open Filter Topology

/-- Full Theorem A with the sole remaining analytic input the sharp
one-site complete-graph logarithmic Sobolev inequality. -/
theorem optimalUniformBH_sharp_from_LSI (q : ℕ) [NeZero q] (hq : 2 ≤ q)
    (hLSI : PositivePottsLSI q (gammaPotts q)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ d : ℕ in Filter.atTop,
      optimalUniformBH q d ≤ Real.exp (2*Real.sqrt (2*gammaPotts q)*Real.sqrt (d*Real.log d) +
        K*Real.sqrt (d/Real.log d)*Real.log (Real.log d)) := by
  apply optimalUniformBH_sharp_from_PottsHC q hq
  intro n m hm
  have hm2 : (2:ℝ) ≤ m := by exact_mod_cast hm
  have hp : 1 < 2*(m:ℝ)/(m+1) := by rw [lt_div_iff₀ (by positivity)]; linarith
  have hp2 : 2*(m:ℝ)/(m+1) ≤ 2 := by rw [div_le_iff₀ (by positivity)]; linarith
  exact grossPottsHC_from_LSI q n hq hLSI _ hp hp2

end CyclicBH
#print axioms CyclicBH.optimalUniformBH_sharp_from_LSI
