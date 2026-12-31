import RosWeightedGeomCorollary
import RosWeightedSectionLower
open scoped ENNReal
namespace RosWeighted
noncomputable section
variable (p : ℝ≥0∞) [Fact (1≤p)]
theorem RosenthalV48GeomCorollary (hp : 2<p.toReal) :
    GeomCorollaryBounds p ∧ GeomCorollarySharp p :=
  RosenthalV48GeomCorollary_conditional p hp (sectionDim_lower p hp)
#print axioms RosenthalV48GeomCorollary
end
end RosWeighted
