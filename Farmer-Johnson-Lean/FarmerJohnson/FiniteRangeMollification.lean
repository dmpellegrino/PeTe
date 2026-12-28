import FarmerJohnson.Mollification

/-! A normalized positive mollifier also preserves boundedness, and a
finite-dimensional range can be kept exactly by mollifying within it. -/
noncomputable section
open MeasureTheory Metric ContinuousLinearMap
open scoped Convolution NNReal ContDiff
namespace FarmerJohnson.Mollification

variable {G V : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]

omit [CompleteSpace V] in
theorem smooth_norm_le [MeasurableSpace G] [BorelSpace G] (μ : Measure G)
    [μ.IsAddHaarMeasure] (φ : ContDiffBump (0 : G)) (g : G → V) (B : ℝ)
    (hg : ∀ x, ‖g x‖ ≤ B) (x : G) : ‖smooth μ φ g x‖ ≤ B := by
  simp only [smooth, MeasureTheory.convolution_def, lsmul_apply]
  have hi : Integrable (fun t => φ.normed μ t * B) μ := φ.integrable_normed.mul_const _
  calc
    ‖∫ t, φ.normed μ t • g (x - t) ∂μ‖ ≤ ∫ t, φ.normed μ t * B ∂μ := by
      apply norm_integral_le_of_norm_le hi
      filter_upwards with t
      rw [norm_smul, Real.norm_of_nonneg (φ.nonneg_normed t)]
      exact mul_le_mul_of_nonneg_left (hg (x-t)) (φ.nonneg_normed t)
    _ = B := by rw [integral_mul_const, φ.integral_normed, one_mul]

theorem exists_bounded_smooth_approximation (g : G → V) (L : ℝ≥0) (hg : LipschitzWith L g)
    (B : ℝ) (hB : ∀ x, ‖g x‖ ≤ B) (ε : ℝ) (hε : 0 < ε) :
    ∃ f : G → V, ContDiff ℝ ∞ f ∧ LipschitzWith L f ∧
      (∀ x, dist (f x) (g x) ≤ ε) ∧ ∀ x, ‖f x‖ ≤ B := by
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
    fun x => smooth_norm_le μ φ g B hB x⟩
  change (L : ℝ) * r ≤ ε
  dsimp only [r]
  rw [← mul_div_assoc, div_le_iff₀ hden]
  nlinarith

omit [CompleteSpace V] in
theorem exists_submodule_smooth_approximation (W : Submodule ℝ V) [FiniteDimensional ℝ W]
    (g : G → V) (hgW : ∀ x, g x ∈ W) (L : ℝ≥0) (hg : LipschitzWith L g)
    (B : ℝ) (hB : ∀ x, ‖g x‖ ≤ B) (ε : ℝ) (hε : 0 < ε) :
    ∃ f : G → V, ContDiff ℝ ∞ f ∧ LipschitzWith L f ∧ (∀ x, dist (f x) (g x) ≤ ε) ∧
      (∀ x, ‖f x‖ ≤ B) ∧ ∀ x, f x ∈ W := by
  let g' : G → W := fun x => ⟨g x, hgW x⟩
  have hg' : LipschitzWith L g' := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    exact hg.dist_le_mul x y
  obtain ⟨f', hf'diff, hf'Lip, hf'approx, hf'bound⟩ :=
    exists_bounded_smooth_approximation g' L hg' B (fun x => hB x) ε hε
  refine ⟨fun x => (f' x : V), ?_,
    LipschitzWith.of_dist_le_mul (fun x y => hf'Lip.dist_le_mul x y),
    fun x => hf'approx x, fun x => hf'bound x, fun x => (f' x).property⟩
  exact W.subtypeL.contDiff.comp hf'diff

#print axioms FarmerJohnson.Mollification.smooth_norm_le
#print axioms FarmerJohnson.Mollification.exists_bounded_smooth_approximation
#print axioms FarmerJohnson.Mollification.exists_submodule_smooth_approximation
end FarmerJohnson.Mollification
