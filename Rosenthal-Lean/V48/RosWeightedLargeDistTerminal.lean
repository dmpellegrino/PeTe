import RosWeightedLargeDistTheoremA
import RosWeightedFrameExistence

open scoped ENNReal
open RosWeighted

/-- The full quantitative Theorem A of the revised manuscript, in both scalar
fields and for both norms, with uniform dependence on p and epsilon. -/
theorem RosenthalV48TheoremA (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : 2 < p.toReal) :
    RosenthalV48TheoremAStatement p := by
  obtain ⟨A,C,hA,hC,hframe⟩ := RosenthalV48_frame_real p.toReal hp
  exact RosenthalV48TheoremA_of_frame p hp A C hA.le hC hframe

#print RosenthalV48TheoremAStatement
#print axioms RosenthalV48TheoremA
