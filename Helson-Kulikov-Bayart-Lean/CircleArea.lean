import RadialFlux

noncomputable section
namespace Helson
open MeasureTheory Set
open scoped Real

theorem circle_area {a : ℝ} (ha : 0 ≤ a) (hu : a < 1) :
    (∫ z, (sqDisk a).indicator tauWeight z ∂diskArea) = a/(1-a) := by
  let F := fun t : ℝ => (1-t)⁻¹
  let f := fun t : ℝ => 1/(1-t)^2
  have hd (x : ℝ) (hx : x ∈ uIcc (0:ℝ) a) : HasDerivAt F (f x) x := by
    rw [uIcc_of_le ha] at hx
    simpa [F,f] using ((hasDerivAt_id' x).const_sub 1).inv
      (show 1-x ≠ 0 from (sub_pos.mpr (hx.2.trans_lt hu)).ne')
  have hi : ContinuousOn f (Icc 0 a) :=
    continuousOn_const.div (by fun_prop) (fun x hx => pow_ne_zero _
      (sub_pos.mpr (hx.2.trans_lt hu)).ne')
  have ii : IntervalIntegrable f volume 0 a := hi.intervalIntegrable_of_Icc ha
  rw [radial_area ha hu.le (f := fun x => (1/π)*f x) (by unfold f; fun_prop)
    (by intro z _; unfold tauWeight f; ring), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hd ii]
  unfold F
  have := Real.pi_pos
  have := sub_pos.mpr hu
  field_simp
  ring

theorem circle_constant {R : ℝ} (hr : 0 < R) (hu : R < 1) :
    let A := R^2/(1-R^2)
    Real.sqrt (4*π)*Real.sqrt (A*(1+A)) =
      π * (2 * (R * ((Real.sqrt π)⁻¹ * (1-R^2)⁻¹))) := by
  have h : 0 < 1-R^2 := by nlinarith
  have hp := Real.pi_pos
  have hs := Real.sqrt_pos.mpr hp
  dsimp only
  rw [show 1+R^2/(1-R^2) = 1/(1-R^2) by field_simp,
    div_mul_div_comm, mul_one, ← sq, Real.sqrt_div (sq_nonneg R),
    Real.sqrt_sq hr.le, Real.sqrt_sq h.le, Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 4),
    show Real.sqrt 4 = 2 by norm_num]
  field_simp
  linear_combination 2*R*(1-R^2) * Real.sq_sqrt hp.le

#print axioms circle_area
#print axioms circle_constant
end Helson
