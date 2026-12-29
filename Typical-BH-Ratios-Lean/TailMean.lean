import NetTailC
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

namespace TypicalBH
open MeasureTheory Real Filter
theorem tailMean {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (X : Ω → ℝ) (hm : Measurable X) (hn : ∀ a, 0 ≤ X a) {b c : ℝ}
    (hb : 0 ≤ b) (hc : 0 < c)
    (ht : ∀ t : ℝ, 0 ≤ t → μ.real {a | b + c*t < X a} ≤ 3 * Real.exp (-t)) :
    (∫ a, X a ∂μ) ≤ b + 3*c := by
  by_cases hi : Integrable X μ
  · let Y := fun a => max ((X a - b) / c) 0
    have hy : Integrable Y μ := by
      apply (hi.div_const c).mono_nonneg (show Measurable Y by unfold Y; fun_prop).aestronglyMeasurable
      · exact Eventually.of_forall fun a => le_max_right _ _
      · exact Eventually.of_forall fun a => max_le (div_le_div_of_nonneg_right (sub_le_self _ hb) hc.le) (div_nonneg (hn a) hc.le)
    have h0 (a : Ω) : 0 ≤ Y a := le_max_right _ _
    have h1 : (∫ a, Y a ∂μ) ≤ 3 := by
      rw [hy.integral_eq_integral_meas_lt (Eventually.of_forall h0)]
      calc
        _ ≤ ∫ t in Set.Ioi (0:ℝ), 3 * exp (-t) := by
          refine integral_mono_of_nonneg (Eventually.of_forall fun _ => measureReal_nonneg)
            ((integrableOn_exp_neg_Ioi 0).const_mul 3) ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht0
          have ht' : 0 ≤ t := le_of_lt ht0
          refine (measureReal_mono (μ := μ) ?_).trans (ht t ht')
          intro a ha
          have hl : t < (X a - b) / c := (lt_max_iff.mp ha).resolve_right (not_lt.mpr ht')
          rw [lt_div_iff₀ hc] at hl
          change b + c*t < X a
          linarith
        _ = 3 := by rw [integral_const_mul, integral_exp_neg_Ioi_zero, mul_one]
    calc
      _ ≤ ∫ a, b + c * Y a ∂μ := by
        apply integral_mono hi ((integrable_const b).add (hy.const_mul c))
        intro a
        have ha := (div_le_iff₀ hc).mp (show (X a-b)/c ≤ Y a from le_max_left _ _)
        change X a ≤ b + c * Y a
        linarith
      _ ≤ _ := by
        rw [integral_add (integrable_const b) (hy.const_mul c), integral_const,
          probReal_univ, one_smul, integral_const_mul]
        nlinarith
  · rw [integral_undef hi]
    positivity
#print axioms tailMean
end TypicalBH

