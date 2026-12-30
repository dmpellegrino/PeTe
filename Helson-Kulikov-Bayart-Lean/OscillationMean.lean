import RotationReduction
noncomputable section
namespace Helson
open MeasureTheory Real Metric Set

theorem oscillation_mean {κ r : ℝ} {f : ℂ → ℂ} {c z : ℂ} (hk : 1 < κ) (hu : κ ≤ 2)
    (hr : 0 < r) (hd : DifferentiableOn ℂ f (closedBall c (2*r))) (hz : z ∈ ball c r) (b : ℂ) :
    ‖mazur κ (f z)-mazur κ b‖^2 ≤
      1600000000/r^2 * ∫ y in ball c (2*r), ‖mazur κ (f y)-mazur κ b‖^2 := by
  let V := fun y => ‖mazur κ (f y)-mazur κ b‖
  let d := fun y => 2*r-dist y c
  have nv (y) : 0 ≤ V y := norm_nonneg _
  have cv : ContinuousOn V (closedBall c (2*r)) :=
    (((mazur_continuous hk).comp_continuousOn hd.continuousOn).sub continuousOn_const).norm
  have cd : Continuous d := by unfold d; fun_prop
  have hi : IntegrableOn (fun y => V y ^ 2) (ball c (2*r)) :=
    ((cv.pow 2).integrableOn_compact (isCompact_closedBall _ _)).mono_set ball_subset_closedBall
  have hz' : z ∈ closedBall c (2*r) := mem_closedBall.mpr (by linarith [mem_ball.mp hz])
  obtain ⟨x,hx,hm⟩ := (isCompact_closedBall c (2*r)).exists_isMaxOn ⟨z,hz'⟩
    (cd.continuousOn.mul cv)
  have hmax (y) (hy : y ∈ closedBall c (2*r)) : d y * V y ≤ d x * V x := hm hy
  have hzz : r*V z ≤ d x*V x := (mul_le_mul_of_nonneg_right
    (show r ≤ d z by unfold d; linarith [mem_ball.mp hz]) (nv z)).trans (hmax z hz')
  change V z ^ 2 ≤ 1600000000/r^2 * ∫ y in ball c (2*r), V y ^ 2
  by_cases hv : V z = 0
  · rw [hv,zero_pow (by norm_num : (2:ℕ) ≠ 0)]
    exact mul_nonneg (by positivity) (integral_nonneg fun _ => sq_nonneg _)
  have hdx := pos_of_mul_pos_left ((mul_pos hr ((nv z).lt_of_ne (Ne.symm hv))).trans_le hzz) (nv x)
  have hs (y) (hy : y ∈ ball x (d x/2)) : d x/2 ≤ d y := by
    have h := mem_ball.mp hy
    unfold d at h ⊢
    linarith [dist_triangle y x c]
  have sub : ball x (d x/2) ⊆ ball c (2*r) := by
    intro y hy
    have h := hs y hy
    apply mem_ball.mpr
    unfold d at h hdx
    linarith
  have bound (y) (hy : y ∈ ball x (d x/2)) :
      ‖mazur κ (f y)-mazur κ (f x)‖ ≤ 3*V x := by
    have h1 := hmax y (ball_subset_closedBall (sub hy))
    have h2 := mul_le_mul_of_nonneg_right (hs y hy) (nv y)
    have h3 : V y ≤ 2*V x := by
      apply le_of_mul_le_mul_left _ hdx
      calc
        _ = 2*(d x/2*V y) := by ring
        _ ≤ 2*(d x*V x) := mul_le_mul_of_nonneg_left (h2.trans h1) (by norm_num)
        _ = _ := by ring
    refine (norm_sub_le_norm_sub_add_norm_sub _ (mazur κ b) _).trans ?_
    rw [norm_sub_rev (mazur κ b)]
    change V y + V x ≤ _
    linarith
  have small : ball x (d x/20000) ⊆ ball x (d x/2) := ball_subset_ball (div_le_div_of_nonneg_left hdx.le (by norm_num) (by norm_num))
  have low (y) (hy : y ∈ ball x (d x/20000)) : (V x/2)^2 ≤ V y ^ 2 := by
    have h := mazur_schwarz hk hu (hd.mono (sub.trans ball_subset_closedBall)) (small hy) bound
    have hq : dist y x / (d x/2) ≤ 1/10000 :=
      (div_le_iff₀ (by positivity : 0 < d x/2)).mpr (by linarith [mem_ball.mp hy])
    have hp := (Real.rpow_le_self_of_le_one (div_nonneg dist_nonneg (by positivity))
      (hq.trans (by norm_num)) hk.le).trans hq
    have he := h.trans (mul_le_mul_of_nonneg_left hp (by positivity))
    have he' : ‖mazur κ (f y)-mazur κ (f x)‖ ≤ V x/2 := by
      nlinarith only [he,nv x,sq_nonneg (V x),norm_nonneg (mazur κ (f y)-mazur κ (f x))]
    have ht : V x - V y ≤ ‖mazur κ (f y)-mazur κ (f x)‖ := by
      unfold V
      rw [norm_sub_rev (mazur κ (f y)) (mazur κ (f x))]
      simpa only [sub_sub_sub_cancel_right] using
        (norm_sub_norm_le (mazur κ (f x)-mazur κ b) (mazur κ (f y)-mazur κ b))
    exact pow_le_pow_left₀ (div_nonneg (nv x) (by norm_num)) (by linarith) _
  have hc : IntegrableOn (fun _ : ℂ => (V x/2)^2) (ball x (d x/20000)) :=
    (continuous_const.continuousOn.integrableOn_compact (isCompact_closedBall _ _)).mono_set
      ball_subset_closedBall
  have H := (setIntegral_mono_on hc (hi.mono_set (small.trans sub)) measurableSet_ball low).trans
    (setIntegral_mono_set hi (Filter.Eventually.of_forall fun _ => sq_nonneg _)
      (Filter.Eventually.of_forall fun _ hy => sub (small hy)))
  rw [setIntegral_const,smul_eq_mul,measureReal_def,Complex.volume_ball,ENNReal.toReal_mul,
    ENNReal.toReal_pow,ENNReal.toReal_ofReal (by positivity : 0 ≤ d x/20000)] at H
  simp only [ENNReal.coe_toReal,NNReal.coe_real_pi] at H
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity : 0 < r^2)]
  have H1 := pow_le_pow_left₀ (mul_nonneg hr.le (nv z)) hzz 2
  have H2 := mul_le_mul_of_nonneg_right (show 1 ≤ π by linarith [Real.pi_gt_three])
    (sq_nonneg (d x * V x))
  calc
    _ = (r*V z)^2 := by ring
    _ ≤ (d x*V x)^2 := H1
    _ ≤ π*(d x*V x)^2 := by simpa using H2
    _ = 1600000000*((d x/20000)^2 * π * (V x/2)^2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left H (by norm_num)

#print axioms oscillation_mean
end Helson
