import StripRectangle
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
noncomputable section
namespace Helson
open Real Set MeasureTheory intervalIntegral

theorem strip_section {f : ℝ → ℝ → ℝ} (cf : Continuous f.uncurry) (y : ℝ) :
    Continuous (f y) := cf.comp (continuous_const.prodMk continuous_id :
      Continuous (fun x : ℝ => (y,x)))

theorem strip_differentiate {f v : ℝ → ℝ → ℝ}
    (cf : Continuous f.uncurry) (cv : Continuous v.uncurry)
    (dv : ∀ y x, HasDerivAt (fun s => f s x) (v y x) y) (l u y : ℝ) :
    HasDerivAt (fun s => ∫ x in l..u, f s x) (∫ x in l..u, v y x) y := by
  obtain ⟨B,hB⟩ := ((isCompact_closedBall y 1).prod (isCompact_uIcc (a := l) (b := u))).exists_bound_of_continuousOn cv.continuousOn
  refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := f) (F' := v) (bound := fun _ => B) (x₀ := y) (a := l) (b := u)
    (μ := volume) zero_lt_one (Filter.Eventually.of_forall fun s =>
      (strip_section cf s).aestronglyMeasurable) ((strip_section cf y).intervalIntegrable l u)
    (strip_section cv y).aestronglyMeasurable ?_ intervalIntegrable_const ?_).2
  · exact Filter.Eventually.of_forall fun x hx s hs =>
      hB (s,x) ⟨Metric.ball_subset_closedBall hs, uIoc_subset_uIcc hx⟩
  · exact Filter.Eventually.of_forall fun x _ s _ => dv s x

theorem strip_vertical {g v : ℝ → ℝ} (cg : Continuous g) (cv : Continuous v)
    {l u : ℝ} (h : l ≤ u) :
    |∫ x in l..u, v x| ≤ ∫ x in l..u, √(g x^2 + v x^2) := by
  have hp (x : ℝ) : |v x| ≤ √(g x^2 + v x^2) := by
    apply Real.le_sqrt_of_sq_le
    rw [sq_abs]
    exact le_add_of_nonneg_left (sq_nonneg _)
  have ip := ((cg.pow 2).add (cv.pow 2)).sqrt.intervalIntegrable (μ := volume) l u
  rw [abs_le]
  constructor
  · rw [← intervalIntegral.integral_neg]
    exact integral_mono_on h ip.neg (cv.intervalIntegrable l u) fun x _ => (abs_le.mp (hp x)).1
  · exact integral_mono_on h (cv.intervalIntegrable l u) ip fun x _ => (abs_le.mp (hp x)).2

#print axioms strip_section
#print axioms strip_differentiate
#print axioms strip_vertical
end Helson
