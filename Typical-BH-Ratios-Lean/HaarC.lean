import Ratios
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Haar.Unique
namespace TypicalBH
open Torus MeasureTheory
noncomputable section
local instance : MeasurableSpace Circle := borel Circle
local instance : BorelSpace Circle := ⟨rfl⟩

def circleWhole : TopologicalSpace.PositiveCompacts Circle :=
  ⟨⟨Set.univ, isCompact_univ⟩, by simp⟩
def circleProb : Measure Circle := Measure.haarMeasure circleWhole
instance : IsProbabilityMeasure circleProb := ⟨Measure.haarMeasure_self (K₀ := circleWhole)⟩
instance : circleProb.IsHaarMeasure := by unfold circleProb; infer_instance

theorem kernelProduct (n : ℕ) (f : Circle → ℝ) (hf : Continuous f) :
    (∫ u : T n, ∫ z : T 1, ∏ j, f (u j * z 0) ∂μ 1 ∂μ n) =
      (∫ w, f w ∂circleProb)^n := by
  have hi : Integrable (fun p : T n × T 1 => ∏ j, f (p.1 j * p.2 0)) ((μ n).prod (μ 1)) :=
    (show Continuous (fun p : T n × T 1 => ∏ j, f (p.1 j * p.2 0)) by
      fun_prop).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hμ : μ n = Measure.pi (fun _ : Fin n => circleProb) := by
    letI : (μ n).IsHaarMeasure := by unfold μ; infer_instance
    exact Measure.isHaarMeasure_eq_of_isProbabilityMeasure _ _
  have he (z : T 1) : (∫ u : T n, ∏ j, f (u j * z 0) ∂μ n) =
      (∫ w, f w ∂circleProb)^n := by
    rw [hμ]
    simp_rw [mul_comm _ (z 0)]
    rw [integral_fintype_prod_eq_prod (E := fun _ : Fin n => Circle)
      (fun _ w => f (z 0 * w))]
    simp [integral_mul_left_eq_self]
  rw [integral_integral_swap hi]
  simp_rw [he]
  simp
#print axioms kernelProduct
end
end TypicalBH
