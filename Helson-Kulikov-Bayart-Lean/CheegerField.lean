import DiskCalibration
noncomputable section
namespace Helson
open MeasureTheory Filter Topology Set
open scoped Real

theorem cheeger_coefficient {a : ℝ} (ha : a < 1) :
    ∃ q : ℝ → ℝ, ContDiff ℝ 1 q ∧
      (∀ x : ℝ, 0 ≤ x → x < 1 → x * q (x^2) ≤ (Real.sqrt π)⁻¹ * (1-x^2)⁻¹ ∧ 0 ≤ q (x^2)) ∧
      ∀ z : ℂ, ‖z‖^2 ≤ a →
        planeDiv (fieldX q) (fieldY q) z = 2 * Real.sqrt π * tauWeight z := by
  obtain ⟨b,cb,hb,eb⟩ := capped_inverse (show 0 < (1-a)/2 by linarith)
  let q := fun x => (Real.sqrt π)⁻¹ * b (1-x)
  have cq : ContDiff ℝ 1 q := contDiff_const.mul (cb.comp (contDiff_const.sub contDiff_id))
  refine ⟨q,cq,?_,?_⟩
  · intro x hx hu
    obtain ⟨hn,he⟩ := hb (1-x^2) (by nlinarith)
    have hq : 0 ≤ q (x^2) := mul_nonneg (by positivity) hn
    exact ⟨(mul_le_of_le_one_left hq hu.le).trans (mul_le_mul_of_nonneg_left he (by positivity)), hq⟩
  intro z hz
  let x := ‖z‖^2
  have hx : 0 < 1-x := sub_pos.mpr (hz.trans_lt ha)
  have eq : (fun t => t*q t) =ᶠ[𝓝 x] (fun t => t*((Real.sqrt π)⁻¹*(1-t)⁻¹)) := by
    have he : x < (1+a)/2 := by unfold x; linarith
    filter_upwards [gt_mem_nhds he] with t ht
    unfold q
    rw [eb _ (by linarith)]
  have hd := (hasDerivAt_id' x).mul
    ((((hasDerivAt_id' x).const_sub 1).inv hx.ne').const_mul (Real.sqrt π)⁻¹)
  rw [radial_div (cq.differentiable le_rfl _)]
  change 2 * deriv (fun t => t*q t) x = 2 * Real.sqrt π * ((1/π)/(1-x)^2)
  rw [eq.deriv_eq, hd.deriv]
  have hp := Real.pi_pos
  have hs := Real.sqrt_pos.mpr hp
  rw [mul_assoc 2 (Real.sqrt π), show Real.sqrt π * ((1/π)/(1-x)^2) = (Real.sqrt π)⁻¹ * (1/(1-x)^2) by
    field_simp
    nlinarith [Real.sq_sqrt hp.le]]
  field_simp
  ring

#print axioms cheeger_coefficient
end Helson
