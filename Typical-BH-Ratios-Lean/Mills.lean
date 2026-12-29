import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

namespace TypicalBH
open Real MeasureTheory ProbabilityTheory Set Filter Topology

theorem millsGaussian {x : ℝ} (hx : 0 < x) :
    x / (1 + x^2) * ((√(2*π))⁻¹ * exp (-(x^2)/2)) ≤
      (gaussianReal 0 1).real (Ioi x) := by
  let c := (√(2*π))⁻¹
  let f := gaussianPDFReal 0 1
  have hf (t : ℝ) : f t = c * exp (-(t^2)/2) := by
    simp [f, c, gaussianPDFReal]
  have pos (t : ℝ) : 0 ≤ f t := gaussianPDFReal_nonneg _ _ _
  let g := fun t : ℝ => -(f t / t)
  let d := fun t : ℝ => (1 + 1/t^2) * f t
  have hd : ∀ t ∈ Ici x, HasDerivAt g (d t) t := by
    intro t ht
    have ht0 : 0 < t := hx.trans_le ht
    have he : HasDerivAt (fun y : ℝ => -(y^2)/2) (-t) t := by
      convert! (((hasDerivAt_id' t).pow 2).neg.div_const 2) using 1
      ring
    have h : HasDerivAt f (c * (exp (-(t^2)/2) * (-t))) t := by
      rw [show f = _ from funext hf]
      exact he.exp.const_mul c
    convert! (h.div (hasDerivAt_id' t) ht0.ne').neg using 1
    unfold d
    rw [hf]
    field_simp
    ring
  have hp : ∀ t ∈ Ioi x, 0 ≤ d t := by
    intro t _
    exact mul_nonneg (by positivity) (pos _)
  have hg : Tendsto g atTop (𝓝 0) := by
    have hc : Tendsto (fun t : ℝ => c/t) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (show Tendsto (fun t : ℝ => -(c/t)) atTop (𝓝 0) by simpa using hc.neg)
      tendsto_const_nhds ?_ ?_
    · filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
      apply neg_le_neg
      apply div_le_div_of_nonneg_right _ ht.le
      rw [hf]
      exact mul_le_of_le_one_right (by unfold c; positivity)
        (exp_le_one_iff.mpr (by nlinarith [sq_nonneg t]))
    · filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
      exact neg_nonpos.mpr (div_nonneg (pos _) ht.le)
  have hi := integrableOn_Ioi_deriv_of_nonneg' hd hp hg
  have eq := integral_Ioi_of_hasDerivAt_of_nonneg' hd hp hg
  have hfi : IntegrableOn f (Ioi x) := (integrable_gaussianPDFReal _ _).integrableOn
  have hh : (∫ t in Ioi x, d t) ≤ ∫ t in Ioi x, (1 + 1/x^2) * f t := by
    apply setIntegral_mono_on hi (hfi.const_mul _) measurableSet_Ioi
    intro t ht
    exact mul_le_mul_of_nonneg_right (add_le_add le_rfl
      (one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ hx.le (le_of_lt ht) _))) (pos t)
  rw [eq, integral_const_mul] at hh
  unfold g at hh
  rw [zero_sub, neg_neg] at hh
  rw [Measure.real, gaussianReal_apply_eq_integral _ one_ne_zero,
    ENNReal.toReal_ofReal (integral_nonneg pos)]
  change x / (1 + x^2) * (c * exp (-(x^2)/2)) ≤ ∫ t in Ioi x, f t
  rw [← hf]
  apply le_of_mul_le_mul_left _ (show 0 < 1 + 1/x^2 by positivity)
  refine le_trans (le_of_eq ?_) hh
  field_simp
  ring

#print axioms millsGaussian
end TypicalBH

