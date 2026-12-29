import Ratios
import Slepian
namespace TypicalBH
open MeasureTheory ProbabilityTheory Real
theorem slepianCovariance {ι Ω Ω' : Type*} [Fintype ι] [MeasurableSpace Ω]
    [MeasurableSpace Ω'] {P : Measure Ω} {Q : Measure Ω'}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (X : ι → Ω → ℝ) (Y : ι → Ω' → ℝ)
    (hX : HasGaussianLaw (fun ω t => X t ω) P) (hY : HasGaussianLaw (fun ω t => Y t ω) Q)
    (hX0 : ∀ t, ∫ ω, X t ω ∂P = 0) (hY0 : ∀ t, ∫ ω, Y t ω ∂Q = 0)
    (ix : ∀ i j, Integrable (fun w => X i w * X j w) P)
    (iy : ∀ i j, Integrable (fun w => Y i w * Y j w) Q)
    (hvar : ∀ t, ∫ ω, X t ω ^ 2 ∂P = ∫ ω, Y t ω ^ 2 ∂Q)
    (hc : ∀ i j, i ≠ j → (∫ w, X i w * X j w ∂P) ≤ ∫ w, Y i w * Y j w ∂Q)
    (mx : ∀ i, Measurable (X i)) (my : ∀ i, Measurable (Y i)) (τ : ℝ) :
    P {ω | (⨆ t, X t ω) ≤ τ} ≤ Q {ω | (⨆ t, Y t ω) ≤ τ} := by
  exact slepianLowerTail _ _ (Measurable.iSup mx) (Measurable.iSup my) τ
    (solution Y X hY hX hY0 hX0 (fun i => (hvar i).symm)
      (slepianIncrements X Y ix iy hvar hc) τ)

#print axioms slepianCovariance
end TypicalBH
