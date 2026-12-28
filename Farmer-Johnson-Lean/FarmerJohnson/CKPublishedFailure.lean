import FarmerJohnson.CKGraphAvailability
import FarmerJohnson.DRMain

/-! Dvoretzky--Rogers removes the abstract nonsummability premise from
the smooth C(K) counterexample. The remaining premise is precisely the
availability of the compact metric graph realization package. -/
open scoped ENNReal ContDiff
open Set
namespace FarmerJohnson.CK
noncomputable section
universe u

variable {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
variable {K : Type*} [TopologicalSpace K] [CompactSpace K] [T2Space K] [Infinite K]

theorem exists_ck_smooth_all_failure_of_metric_graphs_infiniteDimensional
    (hgraphs : MetricGraphRealizationAvailable X)
    (hX : ¬ FiniteDimensional ℝ X) :
    ∃ F : C(K,ℝ) → X, ContDiff ℝ ∞ F ∧ LipschitzWith 1 F ∧ F 0 = 0 ∧
      IsCompact (closure (range F)) ∧ ∀ p : ℝ, 1 ≤ p → Summing.piLExtended F p = ⊤ := by
  apply exists_ck_smooth_all_failure_of_metric_graphs hgraphs
  intro j
  have hp : 1 ≤ (j:ℝ)+1 := by
    have hnonneg : 0 ≤ (j:ℝ) := Nat.cast_nonneg _
    linarith
  change Summing.piLExtended (ContinuousLinearMap.id ℝ X) ((j:ℝ)+1) = ⊤
  rw [LinearRecovery.piLExtended_eq_linearPiExtended _ _ hp]
  exact DR.dvoretzky_rogers hX _ hp

end
end FarmerJohnson.CK
#print axioms FarmerJohnson.CK.exists_ck_smooth_all_failure_of_metric_graphs_infiniteDimensional
