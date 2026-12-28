import FarmerJohnson.CKChooseAnalytic
import FarmerJohnson.CKBinomialNumeric
import FarmerJohnson.CKFrequentConclusion
open Filter Topology
open scoped ENNReal ContDiff
namespace FarmerJohnson.CK
noncomputable section
universe u

def expansionConstant : ℝ := 1/(4*((200000:ℕ):ℝ))

theorem k4_bad_rate (n : ℕ) (hn : 6 ≤ n) :
    finiteEventMass (fun ξ : K4Assignments n => ¬ stdK4Expanded ξ expansionConstant) ≤ 5/(n:ℝ) := by
  apply profile_expansion_rate n 200000 hn (by decide)
  intro k hk hr
  have hd := Nat.mul_div_le k 200000
  apply shortChooseSum_pow32_le_choose_of_power_bounds n (k/200000) k hk hd hr
  · intro hp; exact shortChooseSum_le_pow_four _ _ hp (by omega)
  · intro _; simpa only [Nat.cast_mul,Nat.cast_ofNat] using choose_ge_div_pow n (128*(k/200000)) (by omega)

theorem k4_expansion_limit : K4ExpansionLimit := by
  refine ⟨expansionConstant, by unfold expansionConstant; positivity, ?_⟩
  have H : Tendsto (fun n : ℕ => 5/(n:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds H ?_ ?_
  · exact Eventually.of_forall fun _ => finiteEventMass_nonneg _
  · filter_upwards [eventually_ge_atTop 6] with n hn using k4_bad_rate n hn

theorem ck_failure_of_frequent_girth {X : Type u} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [CompleteSpace X]
    {K : Type*} [TopologicalSpace K] [CompactSpace K] [T2Space K] [Infinite K]
    (hg : FrequentGirth.{u}) (hX : ¬ FiniteDimensional ℝ X) :
    ∃ F : C(K,ℝ) → X, ContDiff ℝ ∞ F ∧ LipschitzWith 1 F ∧ F 0 = 0 ∧
      IsCompact (closure (Set.range F)) ∧ ∀ p : ℝ, 1 ≤ p → Summing.piLExtended F p = ⊤ :=
  exists_ck_smooth_all_failure_of_metric_graphs_infiniteDimensional
    (metricGraphAvailability_of_frequent_girth hg k4_expansion_limit) hX
end
end FarmerJohnson.CK
#print axioms FarmerJohnson.CK.k4_bad_rate
#print axioms FarmerJohnson.CK.k4_expansion_limit
#print axioms FarmerJohnson.CK.ck_failure_of_frequent_girth
