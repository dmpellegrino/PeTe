import RadialFlux
import SafeReciprocal

noncomputable section
namespace Helson
open MeasureTheory Set
open scoped Real

theorem circle_coefficient {R : ℝ} (hr : 0 < R) (hu : R < 1) :
    ∃ q : ℝ → ℝ, ContDiff ℝ 1 q ∧
      (∀ x : ℝ, 0 ≤ x → x < 1 → x*(q (x^2)) ≤ (Real.sqrt π)⁻¹ * (1-x^2)⁻¹ ∧ 0 ≤ q (x^2)) ∧
      R * q (R^2) = (Real.sqrt π)⁻¹ * (1-R^2)⁻¹ := by
  have hR : 0 < 1-R^2 := by nlinarith
  obtain ⟨b,cb,hb,eb⟩ := capped_inverse hR
  obtain ⟨d,cd,hd,ed⟩ := capped_inverse (sq_pos_of_pos hr)
  let q := fun t => (2*R * d (R^2+t)) * ((Real.sqrt π)⁻¹ * b (1-t))
  refine ⟨q, ?_, ?_, ?_⟩
  · unfold q
    exact (contDiff_const.mul (cd.comp (contDiff_const.add contDiff_id))).mul
      (contDiff_const.mul (cb.comp (contDiff_const.sub contDiff_id)))
  · intro x hx hx'
    have h : 0 < 1-x^2 := by nlinarith
    have h1 := hb _ h
    have h2 := hd (R^2+x^2) (by positivity)
    have h3 := mul_nonneg (show 0 ≤ (Real.sqrt π)⁻¹ by positivity) h1.1
    have h4 : x * (2*R*d (R^2+x^2)) ≤ 1 := by
      rw [ed _ (le_add_of_nonneg_right (sq_nonneg x)), ← mul_assoc, ← div_eq_mul_inv,
        div_le_one (by positivity)]
      nlinarith [sq_nonneg (R-x)]
    unfold q
    rw [← mul_assoc x]
    exact ⟨(mul_le_of_le_one_left h3 h4).trans (mul_le_mul_of_nonneg_left h1.2 (by positivity)),
      mul_nonneg (mul_nonneg (by positivity) h2.1) h3⟩
  · unfold q
    rw [eb _ le_rfl, ed _ (le_add_of_nonneg_right (sq_nonneg R)), ← mul_assoc R,
      show R*(2*R*(R^2+R^2)⁻¹) = 1 by field_simp; ring, one_mul]

theorem radial_flux_value {q : ℝ → ℝ} (cq : ContDiff ℝ 1 q) {a : ℝ} (ha : 0 ≤ a) (hu : a ≤ 1) :
    (∫ z, (sqDisk a).indicator (planeDiv (fieldX q) (fieldY q)) z ∂diskArea) =
      π * (2 * (a*q a)) := by
  have c : ContDiff ℝ 1 (fun t => t*q t) := contDiff_id.mul cq
  have cd := c.continuous_deriv le_rfl
  rw [radial_area ha hu ((continuous_const (y := (2:ℝ))).mul cd).measurable
    (fun z _ => radial_div (cq.differentiable le_rfl _)),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x _ => (c.differentiable le_rfl x).hasDerivAt) (cd.intervalIntegrable _ _),
    zero_mul, sub_zero]

#print axioms circle_coefficient
#print axioms radial_flux_value
end Helson
