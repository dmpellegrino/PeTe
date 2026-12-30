import JacClose
import RealMean
import QuadraticReal
import PeakGrowth

noncomputable section
namespace Helson
open MeasureTheory

variable {p : ℝ} {f : ℂ → ℝ} {H : ℂ → ℂ}

theorem support_size (hp : 1 < p) (hu : p ≤ 2)
    (hi : Integrable f (bergman p)) (hm : 0 ≤ f 0) (hb : f 0 ≤ 1)
    (hl : (∫ x, |f x - 1| ∂bergman p)^2 ≤ 4*(1-f 0))
    (dH : DifferentiableOn ℂ H (Metric.closedBall 0 1))
    (ha : ∀ x, ‖x‖ ≤ 1 → (H x).re ≤ f x - f 0)
    (z : ℂ) (hz : ‖z‖ ≤ 1/2) :
    (H z).re ≤ 51 * Real.sqrt (1-f 0) := by
  letI := bergman_probability hp
  have hz' : ‖z‖ < 1 := by linarith
  have hj : Integrable (fun x => jac (-z) x ^ p * (H x).re) (bergman p) :=
    disk_cont_integrable hp ((jac_continuous hp hz').mul
      (Complex.continuous_re.comp_continuousOn dH.continuousOn))
  have hh : Integrable (fun x => |f x - 1|) (bergman p) := (hi.sub (integrable_const 1)).abs
  have hi' : Integrable (fun x => |f x - 1| + (1-f 0)) (bergman p) :=
    hh.add (integrable_const _)
  have h : ∀ᵐ x ∂bergman p, jac (-z) x ^ p * (H x).re ≤ 17 * (|f x - 1| + (1-f 0)) := by
    filter_upwards [disk_ae p] with x hx
    have hJ : 0 ≤ jac (-z) x ^ p :=
      Real.rpow_nonneg (jac_pos (by rwa [norm_neg] : ‖-z‖ < 1) hx).le _
    have hL : (H x).re ≤ |f x - 1| + (1-f 0) :=
      by linarith only [ha x hx, le_abs_self (f x - 1)]
    exact (mul_le_mul_of_nonneg_left hL hJ).trans
      (mul_le_mul_of_nonneg_right (by linarith [(abs_le.mp (jac_close hp hu hz hx)).2])
        (add_nonneg (abs_nonneg _) (sub_nonneg.mpr hb)))
  have he := integral_mono_ae hj (hi'.const_mul 17) h
  rw [jac_real_mean hp hz' dH, integral_const_mul, integral_add hh (integrable_const _),
    integral_const] at he
  simp only [Measure.real, measure_univ, ENNReal.toReal_one, one_smul] at he
  have hs := Real.sq_sqrt (sub_nonneg.mpr hb)
  have hs' := Real.sqrt_nonneg (1-f 0)
  have hl' : (∫ x, |f x - 1| ∂bergman p) ≤ 2 * Real.sqrt (1-f 0) := by nlinarith
  have ht : 1-f 0 ≤ Real.sqrt (1-f 0) := by nlinarith [mul_nonneg hm (sub_nonneg.mpr hb)]
  linarith only [he,hl',ht]

theorem support_quadratic (hp : 1 < p) (hu : p ≤ 2)
    (hi : Integrable f (bergman p)) (hm : 0 ≤ f 0) (hb : f 0 ≤ 1)
    (hl : (∫ x, |f x - 1| ∂bergman p)^2 ≤ 4*(1-f 0))
    (hmax : ∀ z : ℂ, ‖z‖ ≤ 1 → diskV p z * f z ≤ f 0)
    (dH : DifferentiableOn ℂ H (Metric.closedBall 0 1)) (h0 : H 0 = 0)
    (ha : ∀ x, ‖x‖ ≤ 1 → (H x).re ≤ f x - f 0)
    (z : ℂ) (hz : ‖z‖ ≤ 1/4) :
    |(H z).re| ≤ 1632 * Real.sqrt (1-f 0) * ‖z‖^2 := by
  have ht := support_size hp hu hi hm hb hl dH ha
  have hx (x : ℂ) (h : ‖x‖ ≤ 1/2) : (H x).re ≤ 8*‖x‖^2 :=
    (ha x (by linarith)).trans (peak_growth hp hu hb hmax x h)
  rcases lt_or_eq_of_le (Real.sqrt_nonneg (1-f 0)) with he|he
  · have h := quadratic_real H dH h0 (by positivity : 0 < 51*Real.sqrt (1-f 0)) ht hx z hz
    linarith only [h]
  · rw [← he, mul_zero, zero_mul]
    rw [← he, mul_zero] at ht
    by_contra! h
    have hh := quadratic_real H dH h0 (by positivity : 0 < |(H z).re|/4)
      (fun x h' => (ht x h').trans (by positivity)) hx z hz
    have hq : ‖z‖^2 ≤ 1/16 := by nlinarith [norm_nonneg z]
    linarith only [h,hh,mul_le_mul_of_nonneg_left hq h.le]

#print axioms support_size
#print axioms support_quadratic
end Helson
