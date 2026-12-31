import RosWeightedLargeDistTerminal
import RosWeightedEndpointFinal
import RosWeightedGeomSectionLP
import RosWeightedGeomExtremes
open scoped ENNReal
open RosWeighted
theorem RosenthalV48Main (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : 2 < p.toReal) :
    RosenthalV48TheoremAStatement p ∧
    (endpointUniversal p ℝ ∧ endpointNear p ℝ) ∧
    (endpointUniversal p ℂ ∧ endpointNear p ℂ) :=
  ⟨RosenthalV48TheoremA p hp, RosenthalV48_theoremB_real p hp, RosenthalV48_theoremB_complex p hp⟩
#print axioms RosenthalV48Main
