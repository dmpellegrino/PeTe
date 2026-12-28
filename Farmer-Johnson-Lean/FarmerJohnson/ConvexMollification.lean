import FarmerJohnson.FiniteRangeMollification
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.Topology

/-! The smooth mollification preserves every closed convex range, in particular
the convex hull of a finite set, with no loss in the Lipschitz bound. -/
noncomputable section
open MeasureTheory Metric ContinuousLinearMap Set
open scoped Convolution NNReal ENNReal ContDiff
namespace FarmerJohnson.Mollification

variable {G V : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]

theorem smooth_mem_convex [MeasurableSpace G] [BorelSpace G] (μ : Measure G)
    [μ.IsAddHaarMeasure] (φ : ContDiffBump (0 : G)) (g : G → V) (hg : Continuous g)
    (S : Set V) (hS : Convex ℝ S) (hclosed : IsClosed S) (hmem : ∀ x, g x ∈ S)
    (x : G) : smooth μ φ g x ∈ S := by
  let ρ : G → ℝ≥0 := fun t => Real.toNNReal (φ.normed μ t)
  have hρ : Measurable ρ := φ.continuous_normed.measurable.real_toNNReal
  have hρeq (t : G) : (ρ t : ℝ) = φ.normed μ t :=
    Real.coe_toNNReal _ (φ.nonneg_normed t)
  let ν : Measure G := μ.withDensity fun t => (ρ t : ℝ≥0∞)
  have hρint : Integrable (fun t => (ρ t : ℝ)) μ := by
    simpa only [hρeq] using φ.integrable_normed (μ := μ)
  have hρmass : ∫ t, (ρ t : ℝ) ∂μ = 1 := by
    simp only [hρeq, φ.integral_normed]
  haveI : IsProbabilityMeasure ν := by
    constructor
    change μ.withDensity (fun t => (ρ t : ℝ≥0∞)) univ = 1
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      lintegral_coe_eq_integral ρ hρint, hρmass, ENNReal.ofReal_one]
  have hi : Integrable (fun t => g (x-t)) ν := by
    apply (integrable_withDensity_iff_integrable_smul hρ).2
    simp only [NNReal.smul_def, hρeq]
    exact (φ.hasCompactSupport_normed.convolutionExists_left_of_continuous_right
      (lsmul ℝ ℝ) φ.integrable_normed.locallyIntegrable hg x).integrable
  have hm : (∫ t, g (x-t) ∂ν) ∈ S :=
    hS.integral_mem hclosed (Filter.Eventually.of_forall fun t => hmem (x-t)) hi
  rw [show smooth μ φ g x = ∫ t, g (x-t) ∂ν from by
    simp only [ν, smooth, MeasureTheory.convolution_def, lsmul_apply,
      integral_withDensity_eq_integral_smul hρ, NNReal.smul_def, hρeq]]
  exact hm

theorem exists_convex_smooth_approximation (g : G → V) (L : ℝ≥0) (hg : LipschitzWith L g)
    (S : Set V) (hS : Convex ℝ S) (hclosed : IsClosed S) (hmem : ∀ x, g x ∈ S)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ f : G → V, ContDiff ℝ ∞ f ∧ LipschitzWith L f ∧
      (∀ x, dist (f x) (g x) ≤ ε) ∧ ∀ x, f x ∈ S := by
  letI : MeasurableSpace G := borel _
  letI : BorelSpace G := ⟨rfl⟩
  let μ : Measure G := Measure.addHaar
  letI : μ.IsAddHaarMeasure := by dsimp [μ]; infer_instance
  let r : ℝ := ε / (1 + (L : ℝ))
  have hden : 0 < 1 + (L : ℝ) := by positivity
  have hr : 0 < r := div_pos hε hden
  let φ : ContDiffBump (0 : G) := ⟨r / 2, r, by linarith, by linarith⟩
  refine ⟨smooth μ φ g, smooth_contDiff μ φ g hg.continuous,
    smooth_lipschitz μ φ g L hg, fun x => (smooth_error μ φ g L hg x).trans ?_,
    fun x => smooth_mem_convex μ φ g hg.continuous S hS hclosed hmem x⟩
  change (L : ℝ) * r ≤ ε
  dsimp only [r]
  rw [← mul_div_assoc, div_le_iff₀ hden]
  nlinarith

/-- The finite hull is itself compact, so the approximating map has
relatively compact range without increasing the original hull. -/
theorem exists_finite_hull_smooth_approximation (g : G → V) (L : ℝ≥0) (hg : LipschitzWith L g)
    (S : Set V) (hS : S.Finite) (hmem : ∀ x, g x ∈ convexHull ℝ S)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ f : G → V, ContDiff ℝ ∞ f ∧ LipschitzWith L f ∧
      (∀ x, dist (f x) (g x) ≤ ε) ∧ (∀ x, f x ∈ convexHull ℝ S) ∧
      IsCompact (closure (range f)) := by
  have hcompact : IsCompact (convexHull ℝ S) := hS.isCompact_convexHull
  obtain ⟨f, hfd, hfL, hfε, hfm⟩ :=
    exists_convex_smooth_approximation g L hg (convexHull ℝ S) (convex_convexHull ℝ S)
      hcompact.isClosed hmem ε hε
  refine ⟨f, hfd, hfL, hfε, hfm, hcompact.of_isClosed_subset isClosed_closure ?_⟩
  exact closure_minimal (range_subset_iff.mpr hfm) hcompact.isClosed

#print axioms FarmerJohnson.Mollification.smooth_mem_convex
#print axioms FarmerJohnson.Mollification.exists_convex_smooth_approximation
#print axioms FarmerJohnson.Mollification.exists_finite_hull_smooth_approximation
end FarmerJohnson.Mollification
