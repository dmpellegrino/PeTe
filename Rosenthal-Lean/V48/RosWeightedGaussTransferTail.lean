import RosWeightedGaussTransferScale
open Finset MeasureTheory ProbabilityTheory
namespace RosWeighted
noncomputable section

theorem truncated_power_tail_pointwise {E : Type} [SeminormedAddCommGroup E] (p H : ℝ)
    (hp : 0 ≤ p) (hH : 0 < H) (z : E) :
    0 ≤ ‖z‖^p-truncatedNormPower p H z ∧
    ‖z‖^p-truncatedNormPower p H z ≤ ‖z‖^(p+1)/H := by
  unfold truncatedNormPower
  constructor
  · exact sub_nonneg.mpr (Real.rpow_le_rpow (le_min (norm_nonneg _) hH.le) (min_le_left _ _) hp)
  · by_cases h : ‖z‖ ≤ H
    · rw [min_eq_left h,sub_self]; positivity
    · rw [min_eq_right (le_of_not_ge h)]
      have hz : 0 < ‖z‖ := hH.trans (lt_of_not_ge h)
      have hpow := mul_le_mul_of_nonneg_left (le_of_not_ge h) (Real.rpow_nonneg hz.le p)
      rw [← Real.rpow_add_one hz.ne',← le_div_iff₀ hH] at hpow
      linarith [Real.rpow_nonneg hH.le p]

theorem gaussian_truncated_tail_bound {E : Type} [SeminormedAddCommGroup E] [MeasurableSpace E]
    [OpensMeasurableSpace E] (μ : Measure E) [IsProbabilityMeasure μ]
    (p H : ℝ) (hp : 0 ≤ p) (hH : 0 < H)
    (hi : Integrable (fun z : E => ‖z‖^p) μ)
    (hi1 : Integrable (fun z : E => ‖z‖^(p+1)) μ) :
    |(∫ z, truncatedNormPower p H z ∂μ)-(∫ z, ‖z‖^p ∂μ)| ≤ (∫ z, ‖z‖^(p+1) ∂μ)/H := by
  have hf := integrable_truncatedNormPower μ p H hp hH.le
  have hsub := hi.sub hf
  have hnonneg : 0 ≤ ∫ z : E, (‖z‖^p-truncatedNormPower p H z) ∂μ := integral_nonneg (fun z => (truncated_power_tail_pointwise p H hp hH z).1)
  rw [integral_sub hi hf] at hnonneg
  have h : (∫ z, ‖z‖^p ∂μ)-(∫ z, truncatedNormPower p H z ∂μ) ≤
      (∫ z, ‖z‖^(p+1) ∂μ)/H := by
    rw [← integral_sub hi hf,← integral_div]
    exact integral_mono hsub (hi1.div_const H) (fun z => (truncated_power_tail_pointwise p H hp hH z).2)
  rw [abs_of_nonpos (by linarith)]
  linarith

theorem real_gaussian_tail_uniform (p δ : ℝ) (hp : 0 ≤ p) (hδ : 0 < δ) :
    ∃ H₀ > 0, ∀ H V : ℝ, H₀ ≤ H → 0 ≤ V → V ≤ 1 →
      |(∫ z, truncatedNormPower p H z ∂rosGaussianReal V)-rosGaussianRealBeta p*V^(p/2)| ≤ δ := by
  let B := rosGaussianRealBeta (p+1)
  have hB : 0 ≤ B := integral_nonneg (fun z => Real.rpow_nonneg (norm_nonneg _) _)
  let H₀ := (B+1)/δ
  have hH₀ : 0 < H₀ := by dsimp [H₀]; positivity
  refine ⟨H₀,hH₀,?_⟩
  intro H V hHH hV hV1
  have hH := hH₀.trans_le hHH
  rw [← rosGaussianReal_moment p V hp hV]
  refine (gaussian_truncated_tail_bound (rosGaussianReal V) p H hp hH
    (rosGaussianReal_integrable_rpow V p hV hp)
    (rosGaussianReal_integrable_rpow V (p+1) hV (by linarith))).trans ?_
  rw [rosGaussianReal_moment (p+1) V (by linarith) hV]
  have hpow : V^((p+1)/2) ≤ 1 := by
    simpa using Real.rpow_le_rpow hV hV1 (by linarith : 0 ≤ (p+1)/2)
  have hh : B*V^((p+1)/2) ≤ B := by simpa using mul_le_mul_of_nonneg_left hpow hB
  refine (div_le_div_of_nonneg_right hh hH.le).trans ?_
  have hhh := mul_le_mul_of_nonneg_left hHH hδ.le
  have he : δ*H₀ = B+1 := by dsimp [H₀];field_simp
  rw [he] at hhh
  exact (div_le_iff₀ hH).mpr (by linarith)

theorem complex_gaussian_tail_uniform (p δ : ℝ) (hp : 0 ≤ p) (hδ : 0 < δ) :
    ∃ H₀ > 0, ∀ H V : ℝ, H₀ ≤ H → 0 ≤ V → V ≤ 1 →
      |(∫ z, truncatedNormPower p H z ∂rosGaussianComplex V)-rosGaussianComplexBeta p*V^(p/2)| ≤ δ := by
  let B := rosGaussianComplexBeta (p+1)
  have hB : 0 ≤ B := integral_nonneg (fun z => Real.rpow_nonneg (norm_nonneg _) _)
  let H₀ := (B+1)/δ
  have hH₀ : 0 < H₀ := by dsimp [H₀]; positivity
  refine ⟨H₀,hH₀,?_⟩
  intro H V hHH hV hV1
  have hH := hH₀.trans_le hHH
  rw [← rosGaussianComplex_moment p V hp hV]
  refine (gaussian_truncated_tail_bound (rosGaussianComplex V) p H hp hH
    (rosGaussianComplex_integrable_rpow V p hV hp)
    (rosGaussianComplex_integrable_rpow V (p+1) hV (by linarith))).trans ?_
  rw [rosGaussianComplex_moment (p+1) V (by linarith) hV]
  have hpow : V^((p+1)/2) ≤ 1 := by
    simpa using Real.rpow_le_rpow hV hV1 (by linarith : 0 ≤ (p+1)/2)
  have hh : B*V^((p+1)/2) ≤ B := by simpa using mul_le_mul_of_nonneg_left hpow hB
  refine (div_le_div_of_nonneg_right hh hH.le).trans ?_
  have hhh := mul_le_mul_of_nonneg_left hHH hδ.le
  have he : δ*H₀ = B+1 := by dsimp [H₀];field_simp
  rw [he] at hhh
  exact (div_le_iff₀ hH).mpr (by linarith)

#print axioms real_gaussian_tail_uniform
#print axioms complex_gaussian_tail_uniform
end
end RosWeighted
