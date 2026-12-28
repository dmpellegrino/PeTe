import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Convolution

/-! Smooth Lipschitz approximation by normalized compactly supported convolution.
The Lipschitz constant is retained, with a uniform quantitative error bound. -/
noncomputable section
open MeasureTheory Metric ContinuousLinearMap
open scoped Convolution NNReal ContDiff
namespace FarmerJohnson.Mollification

variable {G V : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
  [FiniteDimensional ℝ G] [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
variable [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsAddHaarMeasure]
variable (φ : ContDiffBump (0 : G))

/-- Convolution with a normalized smooth bump of mass one. -/
def smooth (g : G → V) : G → V :=
  φ.normed μ ⋆[lsmul ℝ ℝ, μ] g

omit [CompleteSpace V] in
theorem smooth_contDiff (g : G → V) (hg : Continuous g) :
    ContDiff ℝ ∞ (smooth μ φ g) := by
  unfold smooth
  exact HasCompactSupport.contDiff_convolution_left (μ := μ)
    (lsmul ℝ ℝ) (φ.hasCompactSupport_normed (μ := μ))
    φ.contDiff_normed hg.locallyIntegrable

omit [CompleteSpace V] in
theorem smooth_lipschitz (g : G → V) (L : ℝ≥0) (hg : LipschitzWith L g) :
    LipschitzWith L (smooth μ φ g) := by
  have hi : ∀ x : G, Integrable (fun t => φ.normed μ t • g (x - t)) μ := by
    intro x
    exact (φ.hasCompactSupport_normed.convolutionExists_left_of_continuous_right
      (lsmul ℝ ℝ) φ.integrable_normed.locallyIntegrable hg.continuous x).integrable
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  change dist ((φ.normed μ ⋆[lsmul ℝ ℝ, μ] g) x)
      ((φ.normed μ ⋆[lsmul ℝ ℝ, μ] g) y) ≤ _
  simp only [MeasureTheory.convolution_def, lsmul_apply, dist_eq_norm]
  rw [← integral_sub (hi x) (hi y)]
  have hib : Integrable (fun t => φ.normed μ t * ((L : ℝ) * ‖x - y‖)) μ :=
    φ.integrable_normed.mul_const _
  calc
    ‖∫ t, φ.normed μ t • g (x - t) - φ.normed μ t • g (y - t) ∂μ‖
        ≤ ∫ t, φ.normed μ t * ((L : ℝ) * ‖x - y‖) ∂μ := by
          apply norm_integral_le_of_norm_le hib
          filter_upwards with t
          rw [← smul_sub, norm_smul, Real.norm_of_nonneg (φ.nonneg_normed t)]
          apply mul_le_mul_of_nonneg_left _ (φ.nonneg_normed t)
          simpa only [← dist_eq_norm, dist_sub_right] using hg.dist_le_mul (x-t) (y-t)
    _ = (L : ℝ) * ‖x-y‖ := by rw [integral_mul_const, φ.integral_normed, one_mul]

theorem smooth_error (g : G → V) (L : ℝ≥0) (hg : LipschitzWith L g) (x : G) :
    dist (smooth μ φ g x) (g x) ≤ (L : ℝ) * φ.rOut := by
  apply dist_convolution_le (mul_nonneg L.coe_nonneg φ.rOut_pos.le)
    φ.support_normed_eq.subset φ.nonneg_normed φ.integral_normed hg.continuous.aestronglyMeasurable
  intro y hy
  exact (hg.dist_le_mul y x).trans (mul_le_mul_of_nonneg_left (mem_ball.mp hy).le L.coe_nonneg)

omit [MeasurableSpace G] [BorelSpace G] μ φ in
/-- A uniformly close smooth map with exactly the original Lipschitz bound. -/
theorem exists_smooth_approximation (g : G → V) (L : ℝ≥0) (hg : LipschitzWith L g)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ f : G → V, ContDiff ℝ ∞ f ∧ LipschitzWith L f ∧ ∀ x, dist (f x) (g x) ≤ ε := by
  letI : MeasurableSpace G := borel _
  letI : BorelSpace G := ⟨rfl⟩
  let μ : Measure G := Measure.addHaar
  letI : μ.IsAddHaarMeasure := by dsimp [μ]; infer_instance
  let r : ℝ := ε / (1 + (L : ℝ))
  have hden : 0 < 1 + (L : ℝ) := by positivity
  have hr : 0 < r := div_pos hε hden
  let φ : ContDiffBump (0 : G) := ⟨r / 2, r, by linarith, by linarith⟩
  refine ⟨smooth μ φ g, smooth_contDiff μ φ g hg.continuous,
    smooth_lipschitz μ φ g L hg, fun x => (smooth_error μ φ g L hg x).trans ?_⟩
  change (L : ℝ) * r ≤ ε
  dsimp only [r]
  rw [← mul_div_assoc, div_le_iff₀ hden]
  nlinarith

#print axioms FarmerJohnson.Mollification.smooth_contDiff
#print axioms FarmerJohnson.Mollification.smooth_lipschitz
#print axioms FarmerJohnson.Mollification.smooth_error
#print axioms FarmerJohnson.Mollification.exists_smooth_approximation
end FarmerJohnson.Mollification
