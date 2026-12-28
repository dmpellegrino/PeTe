import FarmerJohnson.ZZZZZZIntegralFactorization
import FarmerJohnson.LipZeroDual

/-! The obstruction applies to the article's genuine canonical evaluation
factorization through L∞ → Lq and the continuous dual of Lip₀(Y).
No reflexivity assumption is introduced: the needed retraction is
constructed in LpTwoBidual and LipZeroDual. -/
open scoped BigOperators ENNReal NNReal
open MeasureTheory NormedSpace
namespace FarmerJohnson.IntegralBlock
noncomputable section
set_option synthInstance.maxHeartbeats 120000
set_option maxHeartbeats 1000000

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]

theorem obsMap_no_LipZero_factorization (s : ObsNets)
    (hs : ¬ ∃ F : cZeroBlocks (E:=ObsE) → lp (ObsTarget s) 2, ∃ L : ℝ≥0,
      LipschitzWith L F ∧ ∀ a : obsSet s, F a = obsMap s a)
    (q : ENNReal) [Fact (1 ≤ q)] :
    ¬ ∃ (A : obsSet s → Lp ℝ ∞ μ)
      (B : Lp ℝ q μ → Dual ℝ (LipZero.Lip0Space (lp (ObsTarget s) 2))) (K L : ℝ≥0),
      LipschitzWith K A ∧ LipschitzWith L B ∧
      ∀ x, B (linfToLp μ q (A x)) = LipZero.evaluation _ (obsMap s x) := by
  exact obsMap_no_factorization_retract μ s hs
    (LipZero.evaluation _) (LipZero.sumEvaluationRetraction (ObsTarget s)) 1
    (LipZero.sumEvaluationRetraction_lipschitz (ObsTarget s))
    (LipZero.sumEvaluationRetraction_left_inverse (ObsTarget s)) q

universe u

/-- One fixed compact countable domain and one fixed actual map work for
every probability space and every exponent q≥1. -/
theorem exists_global_no_LipZero_factorization :
    ∃ s : ObsNets, IsCompact (obsSet s) ∧ (obsSet s).Countable ∧
      Summing.piLExtended (obsMap s) 1 ≤ ENNReal.ofReal 16 ∧
      (∀ (n : ℕ) (x : Fin n → lp (ObsTarget s) 2),
        ∑ i, ‖x i‖^2 ≤ 36 * (((2:ℝ)^n)⁻¹ *
          ∑ r : Fin n → Bool, ‖∑ i, Rademacher.sign (r i) • x i‖^2)) ∧
      ∀ (Ω : Type u) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
        (q : ENNReal) [Fact (1 ≤ q)],
        ¬ ∃ (A : obsSet s → Lp ℝ ∞ μ)
          (B : Lp ℝ q μ → Dual ℝ (LipZero.Lip0Space (lp (ObsTarget s) 2))) (K L : ℝ≥0),
          LipschitzWith K A ∧ LipschitzWith L B ∧
          ∀ x, B (linfToLp μ q (A x)) = LipZero.evaluation _ (obsMap s x) := by
  obtain ⟨s,hcompact,hcount,hsum,hcotype,hbad⟩ := exists_global_graph_obstruction
  exact ⟨s,hcompact,hcount,hsum,hcotype,fun Ω _ μ _ q _ =>
    obsMap_no_LipZero_factorization μ s hbad q⟩

end
end FarmerJohnson.IntegralBlock
#print axioms FarmerJohnson.IntegralBlock.obsMap_no_LipZero_factorization
#print axioms FarmerJohnson.IntegralBlock.exists_global_no_LipZero_factorization
