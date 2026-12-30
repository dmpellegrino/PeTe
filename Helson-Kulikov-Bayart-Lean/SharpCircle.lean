import DiskCalibration
import CircleArea
noncomputable section
namespace Helson
open MeasureTheory Complex
open scoped Real

theorem radial_admissible {q : ℝ → ℝ} (cq : ContDiff ℝ 1 q)
    (hq : ∀ x : ℝ, 0 ≤ x → x < 1 →
      x * q (x^2) ≤ (Real.sqrt π)⁻¹ * (1-x^2)⁻¹ ∧ 0 ≤ q (x^2)) :
    ContDiff ℝ 1 (fieldX q) ∧ ContDiff ℝ 1 (fieldY q) ∧
    ∀ z : ℂ, ‖z‖ < 1 → fieldX q z ^ 2 + fieldY q z ^ 2 ≤ tauWeight z := by
  have c := cq.comp (contDiff_norm_sq ℝ (E := ℂ))
  refine ⟨reCLM.contDiff.mul c, imCLM.contDiff.mul c, ?_⟩
  intro z hz
  obtain ⟨h,h'⟩ := hq _ (norm_nonneg z) hz
  have hs := pow_le_pow_left₀ (mul_nonneg (norm_nonneg z) h') h 2
  rw [mul_pow, mul_pow, inv_pow, Real.sq_sqrt Real.pi_pos.le, inv_pow] at hs
  unfold fieldX fieldY tauWeight
  rw [mul_pow, mul_pow, ← add_mul, show z.re^2+z.im^2 = ‖z‖^2 by rw [Complex.sq_norm, Complex.normSq_apply, sq, sq],
    one_div, div_eq_mul_inv]
  exact hs

theorem circle_flux {R : ℝ} (hr : 0 < R) (hu : R < 1) :
    let K := sqDisk (R^2)
    let A := ∫ z, K.indicator tauWeight z ∂diskArea
    ∃ X Y : ℂ → ℝ, ContDiff ℝ 1 X ∧ ContDiff ℝ 1 Y ∧
      (∀ z : ℂ, ‖z‖ < 1 → X z ^ 2 + Y z ^ 2 ≤ tauWeight z) ∧
      (∫ z, K.indicator (planeDiv X Y) z ∂diskArea) =
        Real.sqrt (4*π)*Real.sqrt (A*(1+A)) := by
  obtain ⟨q,cq,hq,he⟩ := circle_coefficient hr hu
  obtain ⟨cx,cy,hw⟩ := radial_admissible cq hq
  have h : R^2 < 1 := by nlinarith
  refine ⟨_,_,cx,cy,hw,?_⟩
  dsimp only
  rw [radial_flux_value cq (sq_nonneg R) h.le, circle_area (sq_nonneg R) h,
    circle_constant hr hu, ← he]
  ring

#print axioms radial_admissible
#print axioms circle_flux
end Helson
