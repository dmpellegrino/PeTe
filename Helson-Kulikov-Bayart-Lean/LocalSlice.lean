import FractionalSum
noncomputable section
namespace Helson
open MeasureTheory Real Set Metric MvPolynomial
variable {n : ℕ} {p κ X : ℝ} {w z : ℂ}

def pulledSlice (p κ : ℝ) (P : MvPolynomial (Fin n) ℂ) (i : Fin n)
    (w : ℂ) (y : Fin n → ℂ) (u : ℂ) :=
  analyticSlice p κ P i w (phi (-w) u) y

theorem pulled_diff (hp : 1 < p) (hk : 1 < κ) (P : MvPolynomial (Fin n) ℂ)
    (i : Fin n) (hw : ‖w‖ < 1) (y : Fin n → ℂ) :
    DifferentiableOn ℂ (pulledSlice p κ P i w y) (ball 0 1) := by
  have hw' : ‖-w‖ < 1 := by rwa [norm_neg]
  have hd : DifferentiableOn ℂ (phi (-w)) (ball 0 1) := by
    intro u hu
    rw [mem_ball,dist_zero_right] at hu
    exact (phi_deriv hw' hu.le).differentiableAt.differentiableWithinAt
  exact (analyticSlice_diff hp hk P i hw y).comp hd (by
    intro u hu
    rw [mem_ball,dist_zero_right] at hu
    rw [mem_closedBall,dist_zero_right]
    exact phi_disk hw' hu.le)

theorem pulled_identity (P : MvPolynomial (Fin n) ℂ) (i : Fin n)
    (hw : ‖w‖ < 1) (hz : ‖z‖ < 1) (y : Fin n → ℂ) (p κ : ℝ) :
    rawKernel p κ w z * mazur κ (pulledSlice p κ P i w y z) =
      mazur κ (eval (Function.update y i z) P) := by
  have hw' : ‖-w‖ < 1 := by rwa [norm_neg]
  have he := phi_left hw' hz.le
  rw [neg_neg] at he
  have h := kernel_inverse p κ hw (phi_disk hw' hz.le)
  rw [he] at h
  rw [pulledSlice,analyticSlice,he,mazur_product,← mul_assoc,h,one_mul]

theorem local_ball (hz : ‖z‖ < 1) (hx : radialDepth z ≤ X) :
    ball z (exp (-X)/2) ⊆ ball (0:ℂ) 1 := by
  have h0 : 0 < 1-‖z‖^2 := by nlinarith [norm_nonneg z]
  have he := exp_le_exp.mpr (neg_le_neg hx)
  rw [depth_formula hz,neg_neg,exp_log h0] at he
  intro u hu
  rw [mem_ball] at hu ⊢
  have h := dist_triangle u z 0
  rw [dist_zero_right] at h
  rw [dist_zero_right] at h ⊢
  nlinarith [sq_nonneg (1-‖z‖)]

theorem pulled_motion (hp : 1 < p) (hk : 1 < κ) (hu : κ ≤ 2)
    (P : MvPolynomial (Fin n) ℂ) (i : Fin n) (hw : ‖w‖ < 1)
    (hz : ‖z‖ < 1) (hx : radialDepth z ≤ X) (y : Fin n → ℂ)
    {D : ℝ} (hb : ∀ u ∈ ball z (exp (-X)/2),
      ‖mazur κ (pulledSlice p κ P i w y u) - mazur κ (pulledSlice p κ P i w y z)‖ ≤ D)
    (θ : ℝ) (ht : exp X*‖(1:ℂ)-Complex.exp (θ*Complex.I)‖ < 1/2) :
    ‖mazur κ (pulledSlice p κ P i w y (turn θ z)) -
      mazur κ (pulledSlice p κ P i w y z)‖^2 ≤ 1024*D^2*fracGap κ (exp X) θ := by
  let b := exp X*‖(1:ℂ)-Complex.exp (θ*Complex.I)‖
  have h0 : 0 ≤ b := by unfold b; positivity
  have h1 : b < 1/2 := ht
  have hd : dist (turn θ z) z / (exp (-X)/2) ≤ 2*b := by
    rw [dist_comm,dist_eq_norm,show z-turn θ z = (1-Complex.exp (θ*Complex.I))*z by
      rw [turn,sub_mul,one_mul],norm_mul,exp_neg]
    unfold b
    field_simp
    linarith only [mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (norm_nonneg ((1:ℂ)-Complex.exp (θ*Complex.I))) hz.le) (exp_pos X).le]
  have hm : turn θ z ∈ ball z (exp (-X)/2) :=
    mem_ball.mpr ((div_lt_one (by positivity)).mp (hd.trans_lt (by linarith)))
  have hs := mazur_schwarz hk hu ((pulled_diff hp hk P i hw y).mono (local_ball hz hx)) hm hb
  refine hs.trans (le_trans (mul_le_mul_of_nonneg_left
    (rpow_le_rpow (by positivity) hd (by linarith : 0 ≤ κ)) (by positivity)) ?_)
  change _ ≤ 1024*D^2*min 1 (b^κ)
  rw [min_eq_right (rpow_le_one h0 (by linarith) (by linarith)),mul_rpow (by norm_num) h0,← mul_assoc]
  have h2 : (2:ℝ)^κ ≤ 4 :=
    (rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) hu).trans_eq
      (by rw [rpow_two]; norm_num : (2:ℝ)^(2:ℝ) = 4)
  exact mul_le_mul_of_nonneg_right (by linarith only [mul_le_mul_of_nonneg_left h2 (sq_nonneg D)]) (rpow_nonneg h0 _)

#print axioms pulled_motion
end Helson
