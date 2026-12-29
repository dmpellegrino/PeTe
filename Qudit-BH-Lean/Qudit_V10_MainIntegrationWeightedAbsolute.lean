/- The concrete weighted estimate for every supported finite tensor expansion. -/
import Qudit_V10_MainIntegrationWeightedTransfer
import Qudit_V10_WeightedIntegrationGrouped
open scoped BigOperators
open Classical QuditResidualIntegration QuditExponentSelection QuditMatrixLeft
namespace QuditMainIntegration
noncomputable section
attribute [local instance 10000] decEqUniform
set_option maxHeartbeats 500000

theorem groupedHermitian_absolute (K : ℕ) [Nonempty (Fin K)] (hK : 2≤K) :
    GroupedHermitianEstimate K 384 := by
  intro ν _ r hr Y hY hYsa b blk hb w hw
  have hc : Fintype.card (Option (Alphabet K)) = Fintype.card (Fin K) * Fintype.card (Fin K) := by
    simp only [Fintype.card_option,Fintype.card_fin]
    have hp : 1 ≤ K^2 := by nlinarith
    simpa only [pow_two] using Nat.sub_add_cancel hp
  exact weighted_grouped_hermitian blk hr Y hY hYsa hc b hb w hw

theorem weightedTerms_absolute (K : ℕ) [Nonempty (Fin K)] (hK : 2≤K) :
    WeightedTermsEstimate K 384 :=
  weightedTerms_of_groupedHermitian K hK 384 (groupedHermitian_absolute K hK)

end
end QuditMainIntegration
#print axioms QuditMainIntegration.groupedHermitian_absolute
#print axioms QuditMainIntegration.weightedTerms_absolute
