import EscapeReject
import EscapeLaw
noncomputable section
namespace Helson
open MeasureTheory MvPolynomial Real Set
variable {n : ℕ} {p κ ε R : ℝ}

theorem rejection_bound (hp : 1 < p) (he : 0 < ε) (hu : ε ≤ 1) (hk : 1+ε ≤ κ)
    (P : MvPolynomial (Fin n) ℂ) (hn : ∫ y, polynomialDensity κ P y ∂bergmanLaw n p = 1)
    {w : Fin n → ℂ} (hw : ∀ j, ‖w j‖ < 1) (hr : 1 ≤ R) (H : ℝ) :
    let μ := polyLaw p κ P
    let g := polynomialMarginal p κ P
    let mass := fun t => μ.real (rejected p R H ε g w t)
    let T := H+log (cutoff R)
    Integrable (escapeW p R g w) μ ∧ IntegrableOn mass (Ici T) ∧
    (2/κ)*((1+ε/10)*(∫ t in Ici T, mass t))+log (cutoff R) ≤
      2*(∫ y, escapeW p R g w y ∂μ)+64*log (320/ε) := by
  let μ := polyLaw p κ P
  let g := polynomialMarginal p κ P
  let W := escapeW p R g w
  have hk' : 1 < κ := by linarith
  letI : IsProbabilityMeasure μ := poly_probability hp hk' P hn
  have hcut : 1 ≤ cutoff R :=
    one_le_mul_of_one_le_of_one_le hr (one_le_pow₀ (le_add_of_nonneg_right (log_nonneg hr)))
  have hW (y) : log (cutoff R)/2 ≤ W y := (floorMax_ge _ _ y).1
  obtain ⟨mw,iw⟩ := escapeW_data (R := R) (p := p) (g := g)
    (fun j => (poly_marginal_cont hp hk' P j).measurable) w (radial_integrable_law hp hk' P)
  have hw' : log (cutoff R)/2 ≤ ∫ y, W y ∂μ := by
    simpa using integral_mono (μ := μ) (integrable_const (log (cutoff R)/2)) iw hW
  have hc : 0 ≤ clockCost (ε/10) := by
    apply mul_nonneg (by norm_num)
    exact log_nonneg ((le_div_iff₀ (by positivity : 0 < ε/10)).mpr (by linarith))
  obtain ⟨hi,hm⟩ := rejected_integral (μ := μ) mw iw (log_nonneg hcut) hW hc
    (show 0 ≤ 1+2*(ε/10) by positivity) (by linarith) (rejected p R H ε g w)
    rejected_anti (fun t ht => rejected_cover hw hr he hu ht)
  refine ⟨iw,hi,?_⟩
  have e := clock_cancel he hu hk hw' hc (le_refl (0:ℝ))
    ((mul_le_mul_of_nonneg_left hm (show 0 ≤ 1+ε/10 by positivity)).trans_eq (add_zero _).symm)
  rw [clockCost,show 32/(ε/10) = 320/ε by field_simp; ring,mul_zero,add_zero] at e
  rw [← mul_assoc 2 32,show (2:ℝ)*32 = 64 by norm_num] at e
  exact e

#print axioms rejection_bound
end Helson
