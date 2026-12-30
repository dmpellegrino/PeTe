import RotationReduction
noncomputable section
namespace Helson
open Real Metric Set
open scoped ComplexConjugate
variable {p κ r X : ℝ} {w z u : ℂ}

theorem interior_radius (hz : ‖z‖ < 1) (hx : radialDepth z ≤ X) :
    ‖z‖ ≤ 1-4*(exp (-X)/8) := by
  have he := exp_le_exp.mpr (neg_le_neg hx)
  rw [depth_formula hz,neg_neg,exp_log (by nlinarith [norm_nonneg z])] at he
  nlinarith [sq_nonneg (1-‖z‖)]

theorem double_interior (hr : 0 < r) (hz : ‖z‖ ≤ 1-4*r) :
    closedBall z (2*r) ⊆ ball (0:ℂ) 1 := by
  intro u hu
  rw [mem_closedBall] at hu
  rw [mem_ball,dist_zero_right]
  have h := dist_triangle u z 0
  simp only [dist_zero_right] at h
  linarith

theorem kernel_ratio (hp : 1 < p) (hk : p ≤ κ) (hu : κ ≤ 2)
    (hw : ‖w‖ < 1) (hr : 0 < r) (hz : ‖z‖ ≤ 1-4*r) (hy : u ∈ ball z (2*r)) :
    ‖rawKernel p κ w z‖^2 ≤ 16*‖rawKernel p κ w u‖^2 := by
  have hw' : ‖-w‖ < 1 := by rwa [norm_neg]
  have hz' : ‖z‖ ≤ 1 := by linarith
  have hy' := double_interior hr hz (ball_subset_closedBall hy)
  rw [mem_ball,dist_zero_right] at hy'
  have hd : ‖motionD w u‖ ≤ 2*‖motionD w z‖ := by
    have h0 := (radial_lower hw z).trans (Complex.re_le_norm _)
    have h1 : ‖motionD w u - motionD w z‖ ≤ 2*r := by
      rw [motionD,motionD,add_sub_add_left_eq_sub,← mul_sub,norm_mul,Complex.norm_conj,norm_neg]
      exact (mul_le_of_le_one_left (norm_nonneg _) hw.le).trans
        (by rw [← dist_eq_norm]; exact (mem_ball.mp hy).le)
    linarith [norm_sub_norm_le (motionD w u) (motionD w z)]
  have hj : jac (-w) z ≤ 4*jac (-w) u := by
    have h1 : 0 < ‖motionD w z‖ := norm_pos_iff.mpr (phi_denom hw' hz')
    have h2 : 0 < ‖motionD w u‖ := norm_pos_iff.mpr (phi_denom hw' hy'.le)
    unfold jac
    unfold motionD at h1 h2
    rw [← mul_div_assoc,div_le_div_iff₀ (sq_pos_of_pos h1) (sq_pos_of_pos h2)]
    unfold motionD at hd
    linarith only [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hd 2)
      (show 0 ≤ 1-‖-w‖^2 by nlinarith [norm_nonneg (-w)])]
  rw [raw_kernel_sq p (hp.trans_le hk) hw,raw_kernel_sq p (hp.trans_le hk) hw]
  refine (rpow_le_rpow (jac_pos hw' hz').le hj (by linarith : 0 ≤ p)).trans ?_
  rw [mul_rpow (by norm_num) (jac_pos hw' hy'.le).le]
  apply mul_le_mul_of_nonneg_right _ (rpow_nonneg (jac_pos hw' hy'.le).le _)
  exact (rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 4) (hk.trans hu)).trans_eq
    (by rw [rpow_two]; norm_num)

#print axioms kernel_ratio
end Helson
