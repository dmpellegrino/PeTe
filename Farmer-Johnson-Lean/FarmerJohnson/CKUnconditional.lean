import FarmerJohnson.CKRelativeProof
import FarmerJohnson.CKRelativeGirthConditional
import FarmerJohnson.CKK4Conclusion
open Filter Topology
open scoped ContDiff ENNReal
namespace FarmerJohnson.CK
noncomputable section
universe u
theorem frequent_girth : FrequentGirth.{u} := by
  apply frequentGirth_of_conditional_relative
  intro S inst m
  refine ⟨girthFraction S m,girthFraction_pos S m,?_⟩
  filter_upwards [eventually_gt_atTop 0,
    eventually_ge_atTop (8*Fintype.card (LiftBase S)^(m+1))] with n hn hb
  intro h
  letI : Nonempty (GoodLift S n m) := h
  exact relative_girth S n m hn hb

variable {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
variable {K : Type*} [TopologicalSpace K] [CompactSpace K] [T2Space K] [Infinite K]

theorem graph_availability : MetricGraphRealizationAvailable X :=
  metricGraphAvailability_of_frequent_girth frequent_girth k4_expansion_limit

theorem ck_testing_exact {Y : Type*} [PseudoMetricSpace Y] (T : X → Y) (p : ℝ) (hp : 1≤p) :
    Summing.piLExtended T p = ckTestSup K T p :=
  ck_testing_of_metric_graphs T p hp graph_availability

theorem finite_sup_exact {Y : Type*} [PseudoMetricSpace Y] (T : X → Y) (p : ℝ) (hp : 1≤p) :
    Summing.piLExtended T p = finiteSupNormTestSup T p :=
  finite_sup_norm_testing_of_metric_graphs T p hp graph_availability

theorem ck_smooth_failure [CompleteSpace X] (hX : ¬ FiniteDimensional ℝ X) :
    ∃ F : C(K,ℝ) → X, ContDiff ℝ ∞ F ∧ LipschitzWith 1 F ∧ F 0 = 0 ∧
      IsCompact (closure (Set.range F)) ∧ ∀ p : ℝ, 1 ≤ p → Summing.piLExtended F p = ⊤ :=
  ck_failure_of_frequent_girth frequent_girth hX
end
end FarmerJohnson.CK
#print axioms FarmerJohnson.CK.frequent_girth
#print axioms FarmerJohnson.CK.graph_availability
#print axioms FarmerJohnson.CK.ck_testing_exact
#print axioms FarmerJohnson.CK.finite_sup_exact
#print axioms FarmerJohnson.CK.ck_smooth_failure
