import NetTailC
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

namespace TypicalBH
open MeasureTheory Real Filter
theorem tailIntegrable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (X : Ω → ℝ) (hm : Measurable X) (hn : ∀ a, 0 ≤ X a) {b c : ℝ}
    (hb : 0 ≤ b) (hc : 0 < c)
    (ht : ∀ t : ℝ, 0 ≤ t → μ.real {a | b + c*t < X a} ≤ 3 * Real.exp (-t)) :
    Integrable X μ := by
  let Y := fun a => max ((X a - b) / c) 0
  have h0 (a : Ω) : 0 ≤ Y a := le_max_right _ _
  have hy : Integrable Y μ := by
    have hmY : Measurable Y := by unfold Y; fun_prop
    refine ⟨hmY.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall h0),
      lintegral_eq_lintegral_meas_lt μ (Eventually.of_forall h0) hmY.aemeasurable]
    refine lt_of_le_of_lt (lintegral_mono_ae ?_) (((integrableOn_exp_neg_Ioi 0).const_mul (3:ℝ)).lintegral_lt_top)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht0
    have ht' : 0 ≤ t := le_of_lt ht0
    rw [← ENNReal.ofReal_toReal (measure_ne_top μ _)]
    apply ENNReal.ofReal_le_ofReal
    refine (measureReal_mono (μ := μ) ?_).trans (ht t ht')
    intro a ha
    have hl : t < (X a - b) / c := (lt_max_iff.mp ha).resolve_right (not_lt.mpr ht')
    rw [lt_div_iff₀ hc] at hl
    change b + c*t < X a
    linarith
  refine ((integrable_const b).add (hy.const_mul c)).mono_nonneg hm.aestronglyMeasurable
    (Eventually.of_forall hn) ?_
  filter_upwards with a
  have ha := (div_le_iff₀ hc).mp (show (X a-b)/c ≤ Y a from le_max_left _ _)
  change X a ≤ b + c * Y a
  linarith
#print axioms tailIntegrable
end TypicalBH

