import PolynomialProjection
noncomputable section
namespace Helson
open MeasureTheory Real Set
variable {s a C p : ℝ}

theorem poisson_chord (hs : 0 < s) (hu : s ≤ 1) (t : ℝ) :
    (1-cos t)*poissonDensity s t ≤ 2*s/π := by
  let r := exp (-s)
  have hr : 0 < r := exp_pos _
  have hr1 : r < 1 := exp_lt_one_iff.mpr (by linarith)
  have hr2 : 1 ≤ 3*r := by
    unfold r
    rw [exp_neg,← div_eq_mul_inv,le_div_iff₀ (exp_pos _)]
    linarith [exp_le_exp.mpr hu, exp_one_lt_d9]
  have hn : 1-r^2 ≤ 2*s := by
    unfold r
    nlinarith [add_one_le_exp (-s),sq_nonneg (1-exp (-s))]
  have hq := sub_nonneg.mpr (cos_le_one t)
  have hd := poisson_den_pos hr hr1 t
  unfold poissonDensity
  rw [← mul_div_assoc,div_le_div_iff₀ (mul_pos (by positivity) hd) pi_pos]
  change (1-cos t)*(1-r^2)*π ≤ 2*s*(2*π*((1-r)^2+2*r*(1-cos t)))
  linarith only [mul_le_mul_of_nonneg_right hn (mul_nonneg hq pi_pos.le),
    mul_le_mul_of_nonneg_right hr2 (show 0 ≤ s*π*(1-cos t) by positivity),
    show 0 ≤ s*π*(1-r)^2 by positivity, show 0 ≤ s*π*(1-cos t) by positivity]

theorem poisson_gain (hs : 0 < s) (hu : s ≤ 1) (ha : 0 < a) (hb : a ≤ 1)
    {t g : ℝ} (hg : 0 ≤ g) (h1 : g ≤ C) (h2 : a^2*g ≤ C*(1-cos t)) :
    g*poissonDensity s t ≤ 24*C*s/a * poissonDensity a t := by
  let r := exp (-a)
  have hr : 0 < r := exp_pos _
  have hr1 : r < 1 := exp_lt_one_iff.mpr (by linarith)
  have he : r*exp a = 1 := by unfold r; rw [← exp_add,neg_add_cancel,exp_zero]
  have hn : a/2 ≤ 1-r^2 := by
    have hi : r*(1+a) ≤ 1 := by nlinarith [mul_le_mul_of_nonneg_left (add_one_le_exp a) hr.le]
    nlinarith [mul_nonneg (sub_nonneg.mpr hb) (sub_nonneg.mpr hr1.le)]
  have hq := sub_nonneg.mpr (cos_le_one t)
  have hd := poisson_den_pos hr hr1 t
  have hl : (1-r)^2+2*r*(1-cos t) ≤ a^2+2*(1-cos t) := by
    have h : 1-r ≤ a := by unfold r; linarith [add_one_le_exp (-a)]
    nlinarith [pow_le_pow_left₀ (sub_nonneg.mpr hr1.le) h 2,
      mul_nonneg (sub_nonneg.mpr hr1.le) hq]
  have hx : g*((1-r)^2+2*r*(1-cos t)) ≤ 3*C*(1-cos t) := by
    linarith only [mul_le_mul_of_nonneg_left hl hg,h2,mul_le_mul_of_nonneg_right h1 hq]
  have hc := hg.trans h1
  have hy := mul_le_mul_of_nonneg_right hx (poisson_positive hs t).le
  have hz := mul_le_mul_of_nonneg_left (poisson_chord hs hu t) (show 0 ≤ 3*C by positivity)
  rw [← mul_div_assoc,le_div_iff₀ pi_pos] at hz
  conv_rhs => rw [poissonDensity,← mul_div_assoc]
  rw [le_div_iff₀ (mul_pos (by positivity) hd),div_mul_eq_mul_div,le_div_iff₀ ha]
  change g*poissonDensity s t*(2*π*((1-r)^2+2*r*(1-cos t)))*a ≤ 24*C*s*(1-r^2)
  linarith only [mul_le_mul_of_nonneg_right hy (show 0 ≤ π*a by positivity),
    mul_le_mul_of_nonneg_right hz ha.le,mul_le_mul_of_nonneg_left hn (show 0 ≤ C*s by positivity)]

#print axioms poisson_gain
end Helson
end
noncomputable section
namespace Helson
open MeasureTheory Real Set
variable {s a C p K : ℝ}

theorem energy_gain (hs : 0 < s) (hu : s ≤ 1) (ha : 0 < a) (hb : a ≤ 1)
    (B : OneDisk p) (h1 : ∀ t, oneGap B t ≤ C)
    (h2 : ∀ t, a^2*oneGap B t ≤ C*(1-cos t)) :
    oneEnergy s B ≤ 12*C*s/a := by
  have hi : IntegrableOn (poissonDensity a) (Icc (-π) π) := (poisson_cont ha).continuousOn.integrableOn_Icc (a := -π) (b := π)
  have h := integral_mono_of_nonneg
    (Filter.Eventually.of_forall fun t => mul_nonneg (show 0 ≤ oneGap B t from sq_nonneg _)
      (poisson_positive hs t).le)
    (hi.const_mul (24*C*s/a))
    (Filter.Eventually.of_forall fun t => poisson_gain hs hu ha hb (sq_nonneg _) (h1 t) (h2 t))
  rw [integral_const_mul,poisson_normalized ha] at h
  rw [oneEnergy,angle_formula hs]
  linarith only [h,show 24*C*s/a = 2*(12*C*s/a) by ring]

theorem energy_linear (hp : 1 < p) (hs : 0 < s) (hu : s ≤ 1)
    (hK : 1 ≤ K) (hC : 4 ≤ C) (B : OneDisk p) (hn : ‖B‖ = 1)
    (hg : ∀ t, oneGap B t ≤ C*(K-1)*K*(1-cos t)) :
    oneEnergy s B ≤ 24*C*(K-1)*s := by
  have hc : 0 ≤ C := by linarith
  have hk : 0 < K := by linarith
  have hd := sub_nonneg.mpr hK
  by_cases hl : K ≤ 2
  · apply angular_energy_bound hp hs B (by positivity : 0 ≤ 24*C*(K-1))
    intro t
    exact (hg t).trans (mul_le_mul_of_nonneg_right
      (by nlinarith only [mul_le_mul_of_nonneg_left hl (show 0 ≤ C*(K-1) by positivity),
        show 0 ≤ C*(K-1) by positivity]) (sub_nonneg.mpr (cos_le_one _)))
  have h1 (t) : oneGap B t ≤ C := by
    have h := norm_sub_le B (oneTurn p t B)
    rw [LinearIsometry.norm_map,hn] at h
    exact (pow_le_pow_left₀ (norm_nonneg _) h 2).trans (by norm_num; exact hC)
  have h2 (t) : (1/K)^2*oneGap B t ≤ C*(1-cos t) := by
    refine (mul_le_mul_of_nonneg_left (hg t) (sq_nonneg _)).trans ?_
    have h := mul_nonneg hc (sub_nonneg.mpr (cos_le_one t))
    rw [div_pow,one_pow,one_div,inv_mul_le_iff₀ (sq_pos_of_pos hk)]
    linarith only [mul_nonneg h hk.le]
  refine (energy_gain hs hu (by positivity) (div_le_one_of_le₀ hK hk.le) B h1 h2).trans ?_
  rw [one_div,div_inv_eq_mul]
  nlinarith only [mul_le_mul_of_nonneg_left (show K ≤ 2*(K-1) by linarith)
    (show 0 ≤ C*s by positivity)]

#print axioms energy_linear
end Helson
end
noncomputable section
namespace Helson
open Real Finset
variable {n : ℕ} {R H C D : ℝ} {w : Fin n → ℂ}

theorem kernel_ranks (hw : ∀ j, ‖w j‖ < 1) (hr : 1 ≤ R)
    (he : scale (radii w) (diskK w) (1/R) = (log R)^4)
    (E : Fin n → ℝ) (hc : 0 ≤ C) (hd : 0 ≤ D)
    (hl : ∀ i, diskK w i ≤ R → E i ≤ C*exp (-(H + log (cutoff R)))*(diskK w i-1))
    (hh : ∀ i, R < diskK w i → E i ≤ D*exp (-H)*(1/(1+log (diskK w i))^4)) :
    ∑ i, E i ≤ (C+D)*exp (-H) := by
  have hv : (fun i => 1-(diskK w i)⁻¹) = radii w := by
    funext i
    simp [diskK,radii]
  rw [← hv] at he
  have hl' := scale_low_sum (diskK w) (diskK_ge hw) hr he
  have hh' := scale_high_sum (diskK w) (diskK_ge hw) hr he
  have hp := log_nonneg hr
  have hR : 0 < cutoff R := by unfold cutoff; positivity
  rw [← sum_filter_add_sum_filter_not univ (fun i => diskK w i ≤ R),add_mul]
  simp only [not_le]
  apply add_le_add
  · refine (sum_le_sum fun i hi => hl i (mem_filter.mp hi).2).trans ?_
    rw [← mul_sum]
    refine (mul_le_mul_of_nonneg_left hl' (by positivity)).trans_eq ?_
    rw [neg_add,exp_add,exp_neg (log _),exp_log hR]
    field_simp
  · refine (sum_le_sum fun i hi => hh i (mem_filter.mp hi).2).trans ?_
    rw [← mul_sum]
    exact mul_le_of_le_one_right (by positivity) hh'.le

#print axioms kernel_ranks
end Helson
end
