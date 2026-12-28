module
public import Mathlib.Analysis.Convex.Integral
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.MeasureTheory.Integral.Prod
public section
open MeasureTheory
namespace APSS

/-- Centering and the independent-copy Jensen step. Integrability and
nonnegativity of the two suprema are explicit. -/
theorem symmetrization_jensen_power {Ω T : Type*} [MeasurableSpace Ω] [Nonempty T]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (F : T → Ω → ℝ)
    (hF : ∀ t, Integrable (F t) μ) (r : ℝ) (hr : 1 ≤ r)
    (C : Ω → ℝ) (H : Ω × Ω → ℝ)
    (hC : ∀ ω, C ω = sSup (Set.range fun t => F t ω - ∫ η, F t η ∂μ))
    (hC0 : ∀ ω, 0 ≤ C ω) (hH0 : ∀ w, 0 ≤ H w)
    (hbound : ∀ t ω η, F t ω-F t η ≤ H (ω,η))
    (hCr : Integrable (fun ω => (C ω)^r) μ)
    (hHi : Integrable H (μ.prod μ))
    (hHr : Integrable (fun w => (H w)^r) (μ.prod μ)) :
    (∫ ω, (C ω)^r ∂μ) ≤ ∫ w, (H w)^r ∂(μ.prod μ) := by
  have hr0 : 0 ≤ r := by linarith
  have hineq : ∀ᵐ ω ∂μ, (C ω)^r ≤ ∫ η, (H (ω,η))^r ∂μ := by
    filter_upwards [hHi.prod_right_ae, hHr.prod_right_ae] with ω hω hωr
    have h1 : C ω ≤ ∫ η, H (ω,η) ∂μ := by
      rw [hC ω]
      apply csSup_le (Set.range_nonempty _)
      rintro _ ⟨t,rfl⟩
      have h' := integral_mono ((integrable_const (F t ω)).sub (hF t)) hω
        (fun η => hbound t ω η)
      change (∫ η, F t ω - F t η ∂μ) ≤ ∫ η, H (ω,η) ∂μ at h'
      rw [integral_sub (integrable_const _) (hF t), integral_const] at h'
      simpa using h'
    have h2 := Real.rpow_le_rpow (hC0 ω) h1 hr0
    have h3 := (convexOn_rpow hr).map_integral_le
      (continuousOn_id.rpow_const (fun _ _ => Or.inr hr0)) isClosed_Ici
      (Filter.Eventually.of_forall fun η => show H (ω,η) ∈ Set.Ici 0 from hH0 _)
      hω hωr
    exact h2.trans h3
  have h' := integral_mono_ae hCr hHr.integral_prod_left hineq
  rw [integral_prod _ hHr]
  exact h'

#print axioms symmetrization_jensen_power
end APSS
