import FarmerJohnson.CKProfileDecay
open Filter Topology
open scoped ENNReal ContDiff
namespace FarmerJohnson.CK
noncomputable section
universe u

def ProfileEstimate (h : ℝ) : Prop :=
  ∀ᶠ n : ℕ in atTop, ∃ f : ℕ → ℝ,
    expansionCost h n ≤ f 1 + ∑ k ∈ Finset.Icc 2 (n-2), f k ∧
    f 1 ≤ 1/(n:ℝ) ∧ ∀ k, 2≤k → k+2≤n → f k ≤ 1/(n.choose k:ℝ)

theorem expansionCost_decay {h : ℝ} (hp : ProfileEstimate h) :
    Tendsto (expansionCost h) atTop (𝓝 0) := by
  have H : Tendsto (fun n : ℕ => 5/(n:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds H ?_ ?_
  · exact Eventually.of_forall fun n =>
      (finiteEventMass_nonneg _).trans (stdK4_badExpansion_union_bound h n)
  · filter_upwards [hp,eventually_ge_atTop 4] with n hn hn'
    obtain ⟨f,hf,h1,hk⟩ := hn
    exact hf.trans (sum_profile_decay n hn' f h1 hk)

theorem ck_failure_of_profile_estimate {X : Type u} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [CompleteSpace X]
    {K : Type*} [TopologicalSpace K] [CompactSpace K] [T2Space K] [Infinite K]
    (hg : FrequentGirth.{u}) (h : ℝ) (hh : 0<h) (hp : ProfileEstimate h)
    (hX : ¬ FiniteDimensional ℝ X) :
    ∃ F : C(K,ℝ) → X, ContDiff ℝ ∞ F ∧ LipschitzWith 1 F ∧ F 0 = 0 ∧
      IsCompact (closure (Set.range F)) ∧ ∀ p : ℝ, 1 ≤ p → Summing.piLExtended F p = ⊤ :=
  exists_ck_smooth_all_failure_of_metric_graphs_infiniteDimensional
    (metricGraphAvailability_of_finite_criterion
      (finiteCriterion_of_frequent hg ⟨h,hh,expansionCost_decay hp⟩)) hX
end
end FarmerJohnson.CK
#print axioms FarmerJohnson.CK.expansionCost_decay
#print axioms FarmerJohnson.CK.ck_failure_of_profile_estimate
