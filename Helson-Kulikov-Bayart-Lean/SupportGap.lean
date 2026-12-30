import RealMean
import JacClose
import PowerTangent

noncomputable section
namespace Helson
open MeasureTheory

variable {p : ℝ} {f : ℂ → ℝ} {A : ℂ → ℂ}

/-- Compare a harmonic minorant at z with the one at zero. -/
theorem support_remainder (hp : 1 < p) (hu : p ≤ 2)
    (hi : Integrable f (bergman p)) (ng : ∫ x, f x ∂bergman p = 1)
    (hs : DiskSupports f)
    (dA : DifferentiableOn ℂ A (Metric.closedBall 0 1))
    (h0 : (A 0).re = f 0) (ha : ∀ x, ‖x‖ ≤ 1 → (A x).re ≤ f x)
    {z : ℂ} (hz : ‖z‖ ≤ 1/2) :
    f z - (A z).re ≤ 64 * (1-f 0) * ‖z‖ := by
  have hz' : ‖z‖ < 1 := by linarith
  obtain ⟨B, dB, hb, hb'⟩ := hs z hz'.le
  let D := fun x => B x - A x
  have dD : DifferentiableOn ℂ D (Metric.closedBall 0 1) := dB.sub dA
  let b := max 0 (1-32*‖z‖)
  have ib : Integrable (fun x => (D x).re) (bergman p) := (disk_cont_integrable hp dD.continuousOn).re
  have ia : Integrable (fun x => (A x).re) (bergman p) := (disk_cont_integrable hp dA.continuousOn).re
  have ir : Integrable (fun x => f x - (A x).re) (bergman p) := hi.sub ia
  have ij := disk_cont_integrable hp ((jac_continuous hp hz').mul
    (Complex.continuous_re.comp_continuousOn dD.continuousOn))
  have le : ∀ᵐ x ∂bergman p, jac (-z) x ^ p * (D x).re ≤
      b * (D x).re + (64*‖z‖) * (f x - (A x).re) := by
    filter_upwards [disk_ae p] with x hx
    have h := abs_le.mp (jac_close hp hu hz hx)
    have hJ : 0 ≤ jac (-z) x ^ p :=
      Real.rpow_nonneg (jac_pos (by rwa [norm_neg] : ‖-z‖ < 1) hx).le _
    have hl : b ≤ jac (-z) x ^ p := max_le hJ (by linarith)
    have hu' : jac (-z) x ^ p - b ≤ 64*‖z‖ := by
      have : 1-32*‖z‖ ≤ b := le_max_right _ _
      linarith
    have hD : (D x).re ≤ f x - (A x).re := by
      rw [show (D x).re = (B x).re - (A x).re by simp [D]]
      linarith only [hb' x hx]
    have ht := mul_le_mul_of_nonneg_left hD (sub_nonneg.mpr hl)
    linarith only [ht, mul_le_mul_of_nonneg_right hu' (sub_nonneg.mpr (ha x hx))]
  have h := integral_mono_ae ij ((ib.const_mul b).add (ir.const_mul (64*‖z‖))) le
  change (∫ x, jac (-z) x ^ p * (D x).re ∂bergman p) ≤
    ∫ x, b * (D x).re + (64*‖z‖) * (f x - (A x).re) ∂bergman p at h
  rw [jac_real_mean hp hz' dD, integral_add (ib.const_mul _) (ir.const_mul _),
    integral_const_mul, integral_const_mul, disk_real_mean hp dD,
    integral_sub hi ia,
    ng, disk_real_mean hp dA, h0] at h
  simp only [D, Complex.sub_re, hb, h0] at h
  have ht := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ b from le_max_left _ _)
    (sub_nonpos.mpr (hb' 0 (by simp)))
  linarith only [h,ht]

#print axioms support_remainder
end Helson
