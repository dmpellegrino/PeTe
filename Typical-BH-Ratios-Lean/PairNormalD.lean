import RadiusD
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
namespace TypicalBH
open Radial MeasureTheory ProbabilityTheory Real
open scoped RealInnerProductSpace
noncomputable section
variable {ι : Type} [Fintype ι]

lemma projMeanD (u : EuclideanSpace ℝ ι) :
    (∫ a, ⟪u,a⟫ ∂gaussian (EuclideanSpace ℝ ι)) = 0 := by
  have h := (innerSL ℝ u).integral_comp_comm gaussianId.integrable
  simpa [gaussianMean] using h

lemma projLawD (u : EuclideanSpace ℝ ι) (hu : ‖u‖ = 1) :
    (gaussian (EuclideanSpace ℝ ι)).map (fun a => ⟪√2 • u,a⟫) = gaussianReal 0 1 := by
  have h : HasGaussianLaw (fun a => ⟪√2 • u,a⟫) (gaussian (EuclideanSpace ℝ ι)) :=
    gaussianId.map (innerSL ℝ (√2 • u))
  rw [h.map_eq_gaussianReal, variance_eq_integral (by fun_prop), projMeanD]
  simp only [sub_zero, sq, gaussianCross, real_inner_self_eq_norm_sq, norm_smul, hu,
    mul_one, Real.norm_of_nonneg (sqrt_nonneg _), Real.mul_self_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  norm_num

theorem pairNormalD (v w : EuclideanSpace ℝ ι) (hv : ‖v‖ = 1) (hw : ‖w‖ = 1)
    (ho : inner ℝ v w = 0) (t : ℝ) :
    (gaussian (EuclideanSpace ℝ ι)).real {a | |√2 * inner ℝ v a| ≤ t ∧ |√2 * inner ℝ w a| ≤ t} =
      ((gaussianReal 0 1).real {x | |x| ≤ t})^2 := by
  have h : HasGaussianLaw (fun a => (⟪√2 • v,a⟫, ⟪√2 • w,a⟫)) (gaussian (EuclideanSpace ℝ ι)) :=
    gaussianId.map ((innerSL ℝ (√2 • v)).prod (innerSL ℝ (√2 • w)))
  have hi : IndepFun (fun a => ⟪√2 • v,a⟫) (fun a => ⟪√2 • w,a⟫)
      (gaussian (EuclideanSpace ℝ ι)) := by
    apply h.indepFun_of_covariance_eq_zero
    rw [covariance, projMeanD, projMeanD]
    simp only [sub_zero, gaussianCross]
    simp only [real_inner_smul_left, real_inner_smul_right, ho,
      mul_zero, zero_div]
  have hs : MeasurableSet {x : ℝ | |x| ≤ t} := measurableSet_le measurable_id.abs measurable_const
  have he := hi.measure_inter_preimage_eq_mul _ _ hs hs
  rw [← Measure.map_apply (by fun_prop) hs, ← Measure.map_apply (by fun_prop) hs,
    projLawD v hv, projLawD w hw] at he
  simp only [real_inner_smul_left] at he
  unfold Measure.real
  rw [sq, ← ENNReal.toReal_mul, ← he]
  rfl
#print axioms pairNormalD
end
end TypicalBH
