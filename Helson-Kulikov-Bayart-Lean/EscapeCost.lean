import EscapeEstimate
noncomputable section
namespace Helson
open Real MeasureTheory
open scoped ComplexConjugate

def halfKernel (w z : ℂ) := (1+conj w*z)^(((-1/2:ℝ) : ℂ))

theorem half_sector {a : ℂ} (ha : 0 < a.re) :
    ‖a‖^(-1/2:ℝ) ≤ 2 * (a^(((-1/2:ℝ) : ℂ))).re := by
  have hn : a ≠ 0 := by intro h; simp [h] at ha
  have hb := Complex.abs_arg_le_pi_div_two_iff.mpr ha.le
  have hc := Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg (a.arg * (-1/2)))
    (by linarith [pi_pos] : π/3 ≤ π) (by rw [abs_mul,abs_of_neg (by norm_num : (-1:ℝ)/2 < 0)]; linarith [pi_pos])
  rw [Real.cos_pi_div_three,Real.cos_abs] at hc
  rw [Complex.cpow_def_of_ne_zero hn,Complex.exp_re,Complex.mul_re,Complex.mul_im,
    Complex.ofReal_re,Complex.ofReal_im,Complex.log_re,Complex.log_im,mul_zero,sub_zero,mul_zero,zero_add,
    Real.rpow_def_of_pos (norm_pos_iff.mpr hn)]
  nlinarith [mul_le_mul_of_nonneg_left hc (exp_pos (log ‖a‖ * (-1/2))).le]

theorem half_mean {p : ℝ} (hp : 1 < p) {w : ℂ} (hw : ‖w‖ < 1) :
    Integrable (fun z => (halfKernel w z).re) (bergman p) ∧
    (∫ z, (halfKernel w z).re ∂bergman p) = 1 := by
  let D := fun z : ℂ => 1+conj w*z
  have hd : DifferentiableOn ℂ D (Metric.closedBall 0 1) := by unfold D; fun_prop
  have hm : ∀ z ∈ Metric.closedBall (0:ℂ) 1, D z ∈ Complex.slitPlane := by
    intro z hz
    rw [Metric.mem_closedBall,dist_zero_right] at hz
    apply Complex.mem_slitPlane_of_norm_lt_one
    rw [norm_mul,RCLike.norm_conj]
    exact (mul_le_of_le_one_right (norm_nonneg _) hz).trans_lt hw
  have h : DifferentiableOn ℂ (halfKernel w) (Metric.closedBall 0 1) := hd.cpow_const hm
  refine ⟨(disk_cont_integrable hp h.continuousOn).re,?_⟩
  rw [disk_real_mean hp h]
  simp [halfKernel]

#print axioms half_mean
end Helson
end
noncomputable section
namespace Helson
open Real MeasureTheory Set
open scoped Classical ComplexConjugate
variable {p R : ℝ} {g : ℂ → ℝ} {w z : ℂ}

theorem ratio_quarter (hw : ‖w‖ < 1) (hz : ‖z‖ < 1) :
    ((1-‖w‖^2)⁻¹ / jac (-w) (phi w z))^((1:ℝ)/4) ≤ 2*(halfKernel w z).re := by
  have hn : 0 < 1-‖z‖^2 := by nlinarith [norm_nonneg z]
  have ht : 0 < 1-‖w‖^2 := by nlinarith [norm_nonneg w]
  have he := phi_balance (show ‖-w‖ < 1 by rwa [norm_neg]) (phi_disk hw hz.le)
  rw [phi_left hw hz.le,phi_balance hw hz.le,← mul_assoc] at he
  have hi := mul_right_cancel₀ hn.ne' (he.symm.trans (one_mul _).symm)
  have hd : 0 < (1+conj w*z).re := by
    have h : ‖conj w*z‖ < 1 := by
      rw [norm_mul,RCLike.norm_conj]
      exact (mul_le_of_le_one_right (norm_nonneg _) hz.le).trans_lt hw
    rw [Complex.add_re,Complex.one_re]
    linarith [(abs_le.mp (Complex.abs_re_le_norm (conj w*z))).1]
  have hr : (1-‖w‖^2)⁻¹ / jac (-w) (phi w z) = (‖1+conj w*z‖^2)⁻¹ := by
    rw [div_eq_mul_inv,show (jac (-w) (phi w z))⁻¹ = jac w z from
      inv_eq_of_mul_eq_one_right hi,jac,div_eq_mul_inv,← mul_assoc,inv_mul_cancel₀ ht.ne',one_mul]
  rw [hr,← Real.rpow_two,← Real.rpow_neg_one,← Real.rpow_mul (norm_nonneg _),
    ← Real.rpow_mul (norm_nonneg _),show (2:ℝ)*(-1)*(1/4) = -1/2 by norm_num]
  exact half_sector hd

def innerCost (p : ℝ) (g : ℂ → ℝ) (w : ℂ) :=
  ∫ z in escapeSet p g w 4, g z * max 0 (-log (g z * diskV p z)) ∂bergman p

theorem inner_change (hp : 1 < p) (mg : Measurable g) (hw : ‖w‖ < 1) :
    innerCost p g w = ∫ z in {z | 4 < recentered p g w z},
      recentered p g w z * max 0 (-log (recentered p g w z * diskV p z)) ∂bergman p := by
  have hm := measurableSet_lt (measurable_const (a := (4:ℝ))) (recentered_meas p mg w)
  rw [innerCost,← integral_indicator (escape_meas p mg w 4),← integral_indicator hm,phi_bergman hp hw]
  apply integral_congr_ae
  filter_upwards [disk_ae p] with z hz
  have hs : shift w = phi (-w) := by
    funext x
    simp only [shift,phi,map_neg,neg_mul,sub_eq_add_neg,add_comm x]
  have he : recentered p g w z * diskV p z = g (phi w z)*diskV p (phi w z) := by
    rw [mul_comm,mul_comm (g _)]
    exact recentered_weight p g hw hz
  simp only [escapeSet,Set.indicator,Set.mem_setOf_eq,hs,phi_left hw hz,smul_eq_mul,he]
  split
  · rw [← mul_assoc]; rfl
  · exact mul_zero _

#print axioms inner_change

theorem outer_cost_bound (hp : 1 < p) (hw : ‖w‖ < 1) (mg : Measurable g) (hg : ∀ z, 0 ≤ g z)
    (R : ℝ) :
    let K := (1-‖w‖^2)⁻¹
    (∫ z in (escapeSet p g w 4)ᶜ, g z * testCost p R g w K z ∂bergman p) ≤ 32*rankWeight R K := by
  let K := (1-‖w‖^2)⁻¹
  let c := rankWeight R K
  have hc : 0 ≤ c := by unfold c rankWeight rankCoeff; split <;> positivity
  let E := escapeSet p g w 4
  let F := Eᶜ.indicator (testCost p R g w K)
  have eq : (∫ z in Eᶜ, g z * testCost p R g w K z ∂bergman p) =
      ∫ z, recentered p g w z * F (phi w z) ∂bergman p := by
    have he := recentered_integral hp g hw F
    simp only [smul_eq_mul] at he
    rw [← he,← integral_indicator (escape_meas p mg w 4).compl]
    apply integral_congr_ae
    filter_upwards with z
    by_cases hz : z ∈ escapeSet p g w 4 <;> simp [F,E,indicator,hz]
  obtain ⟨hi,hm⟩ := half_mean hp hw
  have hn := recentered_nonneg p hg hw
  have hf (z) : 0 ≤ F z := by
    unfold F
    apply indicator_nonneg
    intro x _
    unfold testCost
    split
    · exact le_max_left _ _
    split
    · have ha : 0 ≤ K := inv_nonneg.mpr (by nlinarith [norm_nonneg w])
      have hj : 0 ≤ jac (-w) x := div_nonneg (by rw [norm_neg]; nlinarith [norm_nonneg w]) (sq_nonneg _)
      unfold rankCoeff
      positivity
    · exact le_rfl
  refine eq.le.trans ?_
  have he : (∫ z, 32*c*(halfKernel w z).re ∂bergman p) = 32*c := by
    rw [integral_const_mul,hm,mul_one]
  refine le_trans ?_ he.le
  apply integral_mono_of_nonneg (Filter.Eventually.of_forall fun z => mul_nonneg (hn z) (hf _))
    (hi.const_mul (32*c))
  filter_upwards [disk_interior hp] with z hz
  have hb := ratio_quarter hw hz
  have hK : 0 < K := inv_pos.mpr (by nlinarith [norm_nonneg w])
  have hj := jac_pos (show ‖-w‖ < 1 by rwa [norm_neg]) (phi_disk hw hz.le)
  have hv : 0 ≤ (halfKernel w z).re := by
    have hv' := rpow_nonneg (div_nonneg hK.le hj.le) ((1:ℝ)/4)
    change (K / jac (-w) (phi w z))^((1:ℝ)/4) ≤ _ at hb
    linarith
  change recentered p g w z * F (phi w z) ≤ 32*c*(halfKernel w z).re
  by_cases h : phi w z ∈ E
  · rw [show F (phi w z) = 0 from indicator_of_not_mem (show phi w z ∉ Eᶜ from fun hh => hh h) _,mul_zero]
    positivity
  have hlow : recentered p g w z ≤ 4 := by
    have hs : shift w = phi (-w) := by
      funext x
      simp only [shift,phi,map_neg,neg_mul,sub_eq_add_neg,add_comm x]
    change ¬4 < recentered p g w (shift w (phi w z)) at h
    rw [hs,phi_left hw hz.le] at h
    exact le_of_not_gt h
  have hv' : F (phi w z) = 4*(c*(K/jac (-w) (phi w z))^((1:ℝ)/4)) := by
    unfold F
    rw [indicator_of_mem (show phi w z ∈ Eᶜ from h),testCost,if_neg h]
    unfold c rankWeight
    split <;> simp
  refine (mul_le_mul_of_nonneg_right hlow (hf _)).trans ?_
  rw [hv']
  change (K / jac (-w) (phi w z))^((1:ℝ)/4) ≤ _ at hb
  linarith only [mul_le_mul_of_nonneg_left hb hc]

#print axioms outer_cost_bound
end Helson
