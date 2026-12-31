import APSS_PittCompactSelection
import APSS_ClassicalPittSelectProjection

open scoped ENNReal
namespace APSS
noncomputable section

/-- Classical Pitt's compactness theorem for real sequence spaces.
The proof extracts successive finite input and output blocks from hypothetical
noncompactness and contradicts boundedness by a Rademacher-sign average. -/
theorem pitt_classical_compact {p q : ℝ} (hq : 1 ≤ q) (hqp : q < p)
    [Fact (1 ≤ ENNReal.ofReal p)] [Fact (1 ≤ ENNReal.ofReal q)]
    (T : lp (fun _ : ℕ => ℝ) (ENNReal.ofReal p) →L[ℝ] lp (fun _ : ℕ => ℝ) (ENNReal.ofReal q)) :
    IsCompactOperator T := by
  by_contra H
  obtain ⟨ε,hε,hblocks⟩ := pitt_noncompact_next_block ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top T H
  exact pitt_block_selection_projection_impossible hq hqp T hε hblocks

#print axioms pitt_classical_compact

end
end APSS
