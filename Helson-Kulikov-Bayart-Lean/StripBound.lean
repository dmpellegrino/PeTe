import StripIntegral
import StripParams
noncomputable section
namespace Helson
open Real Set MeasureTheory

theorem strip_pointwise {r d y : ℝ} (hd : 0 < d)
    (hy : y ∈ Icc ((stripSlope r-1)/d) ((stripSlope r+1)/d)) (u v : ℝ) :
    √(1-(stripSlope r-d*y)^2)*|u| + (stripSlope r-d*y)*v ≤ √(u^2+v^2) := by
  let z := stripSlope r-d*y
  have hl := (div_le_iff₀ hd).mp hy.1
  have hh := (le_div_iff₀ hd).mp hy.2
  have hz : 0 ≤ 1-z^2 := by
    have hm : -1 ≤ z := by unfold z; linarith
    have hn : z ≤ 1 := by unfold z; linarith
    nlinarith [mul_nonneg (sub_nonneg.mpr hn) (sub_nonneg.mpr hm)]
  let w := √(1-z^2)
  have hw : w^2 = 1-z^2 := Real.sq_sqrt hz
  apply Real.le_sqrt_of_sq_le
  change (w*|u| + z*v)^2 ≤ _
  have he : (w*|u| + z*v)^2 + (z*|u|-w*v)^2 = (w^2+z^2)*(|u|^2+v^2) := by ring
  rw [hw,sub_add_cancel,one_mul,sq_abs] at he
  exact le_trans (le_add_of_nonneg_right (sq_nonneg _)) he.le

theorem strip_bound {r d A : ℝ} (hr : 0 < r) (hu : r < 1) (hd : 0 < d) (ha : 0 ≤ A) :
    isoTarget A ≤ 2 * √π * stripSlope r * A + (√π)⁻¹ *
      (∫ y in (stripSlope r-1)/d..(stripSlope r+1)/d, stripWidth r d y) := by
  have hp := Real.sqrt_pos.mpr Real.pi_pos
  have he : (√π)⁻¹ * π = √π := by
    rw [← div_eq_inv_mul, div_eq_iff hp.ne']
    nlinarith [Real.sq_sqrt Real.pi_pos.le]
  rw [strip_integral hr hu hd, ← mul_assoc (√π)⁻¹, he, isoTarget,
    Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 4),show Real.sqrt 4 = 2 by norm_num]
  linarith only [mul_le_mul_of_nonneg_left (strip_profile hr ha) hp.le]

#print axioms strip_pointwise
#print axioms strip_bound
end Helson
