import RotationReduction
noncomputable section
namespace Helson
open Real Metric Set
variable {κ r X : ℝ} {z : ℂ}

theorem local_product {f B : ℂ → ℂ} (a : ℂ) (hk : 1 < κ) (hu : κ ≤ 2)
    (hd : DifferentiableOn ℂ f (ball z (exp (-X)/8)))
    {D : ℝ} (hb : ∀ u ∈ ball z (exp (-X)/8), ‖mazur κ (f u)-mazur κ a‖ ≤ D)
    (hz : ‖z‖ < 1) (θ : ℝ)
    (ht : exp X*‖(1:ℂ)-Complex.exp (θ*Complex.I)‖ < 1/32)
    (hm : ‖B z - B (turn θ z)‖ ≤ 8*exp X*‖1-Complex.exp (θ*Complex.I)‖ *
      (‖B z‖ + ‖B (turn θ z)‖)) :
    let V := fun u => mazur κ (f u) - mazur κ a
    ‖B z * V z - B (turn θ z)*V (turn θ z)‖^2 ≤
      140000*fracGap κ (exp X) θ*(‖B z‖^2*D^2) := by
  intro V
  let b := exp X*‖(1:ℂ)-Complex.exp (θ*Complex.I)‖
  let u := turn θ z
  let R := exp (-X)/8
  have hr : 0 < R := by unfold R; positivity
  have h0 : 0 ≤ b := by unfold b; positivity
  have h1 : b < 1/32 := ht
  have h2 : dist u z / R ≤ 8*b := by
    unfold u R b
    rw [dist_comm,dist_eq_norm,show z-turn θ z = (1-Complex.exp (θ*Complex.I))*z by
      rw [turn,sub_mul,one_mul],norm_mul,exp_neg]
    field_simp
    linarith only [mul_le_mul_of_nonneg_right (mul_le_of_le_one_right
      (norm_nonneg ((1:ℂ)-Complex.exp (θ*Complex.I))) hz.le) (exp_pos X).le]
  have h3 : u ∈ ball z R := mem_ball.mpr ((div_lt_one hr).mp (h2.trans_lt (by linarith)))
  have h4 (v) (hv : v ∈ ball z R) : ‖mazur κ (f v)-mazur κ (f z)‖ ≤ 2*D := by
    have h := norm_sub_le (V v) (V z)
    unfold V at h
    rw [sub_sub_sub_cancel_right] at h
    linarith only [h,hb v hv,hb z (mem_ball_self hr)]
  have hs := mazur_schwarz hk hu hd h3 h4
  have hD := (norm_nonneg _).trans (hb u h3)
  have hk0 : 0 ≤ κ := by linarith
  have h8 : (8:ℝ)^κ ≤ 64 :=
    (rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 8) hu).trans_eq
      (by rw [rpow_two]; norm_num : (8:ℝ)^(2:ℝ) = 64)
  have hv : ‖V z-V u‖^2 ≤ 65536*D^2*b^κ := by
    unfold V
    rw [sub_sub_sub_cancel_right,norm_sub_rev]
    refine hs.trans ((mul_le_mul_of_nonneg_left
      (rpow_le_rpow (div_nonneg dist_nonneg hr.le) h2 hk0) (by positivity)).trans ?_)
    rw [mul_rpow (by norm_num) h0,← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (rpow_nonneg h0 _)
    linarith only [mul_le_mul_of_nonneg_left h8 (sq_nonneg D)]
  rw [mul_assoc (8:ℝ)] at hm
  change ‖B z-B u‖ ≤ 8*b*(‖B z‖+‖B u‖) at hm
  have hc : ‖B u‖ ≤ 2*‖B z‖ := by
    have h := norm_sub_norm_le (B u) (B z)
    rw [norm_sub_rev] at h
    linarith only [h,hm,mul_le_mul_of_nonneg_right h1.le
      (show 0 ≤ ‖B z‖+‖B u‖ by positivity),norm_nonneg (B z)]
  have hj : ‖B z-B u‖ ≤ 24*b*‖B z‖ := by
    linarith only [hm,mul_le_mul_of_nonneg_left hc h0]
  have hb2 : b^2 ≤ b^κ := by
    rcases h0.eq_or_lt with e|e
    · rw [← e,zero_rpow (by linarith : κ ≠ 0)]; norm_num
    rw [← rpow_two]
    exact rpow_le_rpow_of_exponent_ge e (by linarith) hu
  have hg : fracGap κ (exp X) θ = b^κ := min_eq_right (rpow_le_one h0 (by linarith) hk0)
  rw [hg]
  change ‖B z*V z-B u*V u‖^2 ≤ _
  rw [show B z*V z-B u*V u = B z*(V z-V u)+(B z-B u)*V u by ring]
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2).trans ?_
  rw [norm_mul,norm_mul]
  have h5 := mul_le_mul hj (hb u h3) (norm_nonneg _) (by positivity)
  change ‖B z-B u‖*‖V u‖ ≤ _ at h5
  have h6 := pow_le_pow_left₀ (by positivity) h5 2
  linarith only [sq_nonneg (‖B z‖*‖V z-V u‖-‖B z-B u‖*‖V u‖),h6,
    mul_le_mul_of_nonneg_left hv (sq_nonneg ‖B z‖),
    mul_le_mul_of_nonneg_left hb2 (show 0 ≤ ‖B z‖^2*D^2 by positivity),
    show 0 ≤ ‖B z‖^2*D^2*b^κ by positivity]

#print axioms local_product
end Helson
