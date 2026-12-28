module
public import APSS_AbsorptionAssembly
public import APSS_SymmetrizationSigned
public section
open MeasureTheory
open scoped ENNReal
namespace APSS

/-- The step U^q ≤ D₁(A)^q + 2‖R‖ₕ from the pointwise
centering estimate and the symmetrization inequality. -/
theorem symmetrized_operator_bound {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (M Z R : Ω → ℝ)
    (h q A : ℝ) (hh : 1 ≤ h) (hq : 0 < q) (hA : 0 ≤ A)
    (hM : Measurable M) (hM0 : ∀ ω, 0 ≤ M ω)
    (_hZ0 : ∀ ω, 0 ≤ Z ω) (hZi : MemLp Z (ENNReal.ofReal h) μ)
    (hpoint : ∀ ω, (M ω)^q ≤ A^q+Z ω)
    (hZ : lpNorm Z (ENNReal.ofReal h) μ ≤ 2*lpNorm R (ENNReal.ofReal h) μ) :
    (lpNorm M (ENNReal.ofReal (h*q)) μ)^q ≤ A^q+2*lpNorm R (ENNReal.ofReal h) μ := by
  have hh0 : 0 < h := by linarith
  let p := ENNReal.ofReal h
  have hp : 1 ≤ p := by simpa [p] using ENNReal.ofReal_le_ofReal hh
  let F : Ω → ℝ := fun _ => A^q
  have hF : MemLp F p μ := memLp_const _
  rw [← lpNorm_power_scale μ M h q hh0 hq hM hM0]
  have hmono : lpNorm (fun ω => (M ω)^q) p μ ≤ lpNorm (F+Z) p μ := by
    apply lpNorm_mono_real (hF.add hZi)
    intro ω
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (hM0 ω) _)]
    exact hpoint ω
  have Hadd := lpNorm_add_le hF (g := Z) hp
  have hFn : lpNorm F p μ = A^q := by
    dsimp [F]
    rw [lpNorm_const' (by simp [p,hh0]) (by simp [p])]
    simp [Real.norm_of_nonneg (Real.rpow_nonneg hA _)]
  rw [hFn] at Hadd
  exact (hmono.trans Hadd).trans (add_le_add le_rfl hZ)

#print axioms symmetrized_operator_bound
end APSS
