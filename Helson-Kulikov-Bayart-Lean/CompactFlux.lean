import Helson

noncomputable section
namespace Helson
open MeasureTheory

theorem compact_flux {F : ℂ → ℝ} (hc : ContDiff ℝ 1 F) (hs : HasCompactSupport F) (v : ℂ) :
    Integrable (fun z => fderiv ℝ F z v) volume ∧ (∫ z, fderiv ℝ F z v) = 0 := by
  have hi : Integrable (fun z => fderiv ℝ F z v) volume :=
    ((hc.continuous_fderiv le_rfl).clm_apply continuous_const).integrable_of_hasCompactSupport
      (hs.fderiv_apply ℝ v)
  refine ⟨hi, ?_⟩
  have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (μ := volume) (v := v) (f := fun _ : ℂ => (1:ℝ)) (g := F)
    (by simp) (by simpa using hi)
    (by simpa using (hc.continuous.integrable_of_hasCompactSupport hs :
      Integrable F volume)) (differentiable_const _) (hc.differentiable le_rfl)
  simpa using h

#print axioms compact_flux
end Helson
