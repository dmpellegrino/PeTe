import RankBudget
noncomputable section
namespace Helson
open Real MeasureTheory Set
open scoped ComplexConjugate
variable {n : ℕ} {w : ℂ} {p : ℝ}

def diskClip (z : ℂ) := z / (max 1 ‖z‖ : ℝ)
theorem clip_cont : Continuous diskClip := by
  unfold diskClip
  apply Continuous.div (by fun_prop) (by fun_prop)
  intro z
  exact Complex.ofReal_ne_zero.mpr (zero_lt_one.trans_le (le_max_left _ _)).ne'

theorem clip_norm (z : ℂ) : ‖diskClip z‖ ≤ 1 := by
  have h : 0 < max 1 ‖z‖ := zero_lt_one.trans_le (le_max_left _ _)
  rw [diskClip,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos h,div_le_one h]
  exact le_max_right _ _

theorem clip_eq {z : ℂ} (hz : ‖z‖ ≤ 1) : diskClip z = z := by
  simp [diskClip,max_eq_left hz]

def rankHol (w z : ℂ) := poissonRatio (conj w*z)

theorem rankHol_diff (hw : ‖w‖ < 1) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    DifferentiableAt ℂ (rankHol w) z := by
  have he := phi_denom (show ‖-w‖ < 1 by rwa [norm_neg]) hz
  rw [map_neg,neg_mul,← sub_eq_add_neg] at he
  unfold rankHol poissonRatio
  exact DifferentiableAt.div (by fun_prop) (by fun_prop) he

theorem rankHol_bound (w : ℂ) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    jac (-w) z ≤ (rankHol w z).re := by
  have he (a : ℂ) : 1+‖a‖^2-2*a.re = ‖1-a‖^2 := by
    rw [Complex.sq_norm,Complex.sq_norm,Complex.normSq_sub,Complex.normSq_one,one_mul,Complex.conj_re]
  rw [rankHol,poissonRatio_re,he,jac,norm_neg,map_neg,neg_mul,← sub_eq_add_neg]
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  rw [norm_mul,RCLike.norm_conj]
  exact sub_le_sub_left (pow_le_pow_left₀ (by positivity)
    (mul_le_of_le_one_right (norm_nonneg _) hz) 2) _

theorem rankHol_average (hw : ‖w‖ < 1) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    (∫ t in Icc (-π) π, (rankHol w (turn t z)).re) = 2*π := by
  have hd : DifferentiableOn ℂ (rankHol w) (Metric.closedBall 0 1) := by
    intro x hx
    rw [Metric.mem_closedBall,dist_zero_right] at hx
    exact (rankHol_diff hw hx).differentiableWithinAt
  let F := fun t => rankHol w (turn t z)
  have cf : Continuous F := by
    apply continuous_iff_continuousAt.mpr
    intro t
    exact (rankHol_diff hw (show ‖turn t z‖ ≤ 1 by rwa [turn_norm])).continuousAt.comp
      (f := fun s => turn s z) (by unfold turn; fun_prop)
  have hf : Function.Periodic F (2*π) := by
    intro t
    simp only [F,turn,Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_ofNat,
      Complex.exp_mul_I_periodic t]
  have he := hf.intervalIntegral_add_eq (-π) 0
  rw [show -π+2*π = π by ring,zero_add,intervalIntegral.integral_of_le
    (by linarith [pi_pos] : -π ≤ π),intervalIntegral.integral_of_le two_pi_pos.le] at he
  have ht := he.trans (turn_mean _ hd hz)
  have hi : IntegrableOn F (Ioc (-π) π) := cf.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  rw [integral_Icc_eq_integral_Ioc]
  change (∫ t in Ioc (-π) π, (F t).re) = _
  refine (integral_re hi).trans ?_
  rw [ht]
  change ((2:ℂ)*π * rankHol w 0).re = _
  simp [rankHol,poissonRatio]

#print axioms rankHol_average

def rankMajor (w : ℂ) (j : Fin n) (y : Fin n → ℂ) :=
  (rankHol w (diskClip (y j))).re

theorem major_cont (hw : ‖w‖ < 1) (j : Fin n) : Continuous (rankMajor w j) := by
  apply continuous_iff_continuousAt.mpr
  intro y
  have hc := (clip_cont.comp (continuous_apply j)).continuousAt (x := y)
  have hd := (rankHol_diff hw (clip_norm (y j))).continuousAt.comp (f := diskClip ∘ fun x : Fin n → ℂ => x j) hc
  exact Complex.continuous_re.continuousAt.comp (f := rankHol w ∘ diskClip ∘ fun x : Fin n → ℂ => x j) hd

theorem major_mass (hp : 1 < p) (hw : ‖w‖ < 1) (j : Fin n)
    {q : (Fin n → ℂ) → ℝ} (cq : Continuous q) (hq : ∀ y, 0 ≤ q y)
    (nq : ∫ y, q y ∂bergmanLaw n p = 1) :
    (∫ y, rankMajor w j y * orbitMean q y ∂bergmanLaw n p) = 1 := by
  have hn (y : Fin n → ℂ) : 0 ≤ rankMajor w j y :=
    (jac_pos (show ‖-w‖ < 1 by rwa [norm_neg]) (clip_norm (y j))).le.trans
      (rankHol_bound w (clip_norm (y j)))
  have cm := orbit_cont_mean cq
  have ht := orbit_transfer hp (major_cont hw j) hn cm.measurable (orbit_fixed q)
    (joint_cont_integrable hp ((orbit_cont_mean (major_cont hw j)).mul cm))
  refine ht.2.trans (Eq.trans ?_ ((orbit_mass hp cq hq).trans nq))
  apply integral_congr_ae
  filter_upwards [interior_ae n hp] with y hy
  have he (t : ℝ) : rankMajor w j (orbit t y) = (rankHol w (turn t (y j))).re := by
    change (rankHol w (diskClip (turn t (y j)))).re = _
    rw [clip_eq (by rw [turn_norm]; exact (hy j).le)]
  simp only [orbitMean,he,rankHol_average hw (hy j).le,div_self two_pi_pos.ne',one_mul]

#print axioms major_mass

theorem rank_integral (hp : 1 < p) (hw : ‖w‖ < 1) (j : Fin n)
    {q : (Fin n → ℂ) → ℝ} (cq : Continuous q) (hq : ∀ y, 0 ≤ q y)
    (nq : ∫ y, q y ∂bergmanLaw n p = 1) :
    let A := coordDensity p (orbitMean q) j
    Integrable (fun z => A z * jac (-w) z) (bergman p) ∧
    (∫ z, A z * jac (-w) z ∂bergman p) ≤ 1 := by
  let A := coordDensity p (orbitMean q) j
  have cm := orbit_cont_mean cq
  have ca : Continuous A := slice_continuous hp _ cm j
  have na (z) : 0 ≤ A z := integral_nonneg fun _ => orbit_nonneg hq _
  have hi : Integrable (fun z => A z * jac (-w) z) (bergman p) := by
    apply disk_cont_integrable hp
    intro z hz
    rw [Metric.mem_closedBall,dist_zero_right] at hz
    exact (ca.continuousAt.mul (test_jac_cont hw hz)).continuousWithinAt
  have hm := coord_marginal hp _ cm (orbit_nonneg hq) ((orbit_mass hp cq hq).trans nq)
  obtain ⟨ht,et⟩ := density_transfer (measurable_pi_apply j) (hm j) cm.measurable
    (orbit_nonneg hq) ca.measurable na (jac (-w)) (by unfold jac; fun_prop) hi
  refine ⟨hi,?_⟩
  dsimp only
  rw [← et,← major_mass hp hw j cq hq nq]
  apply integral_mono_ae ht (joint_cont_integrable hp ((major_cont hw j).mul cm))
  filter_upwards [interior_ae n hp] with y hy
  change orbitMean q y * jac (-w) (y j) ≤ rankMajor w j y * orbitMean q y
  rw [mul_comm,rankMajor,clip_eq (hy j).le]
  exact mul_le_mul_of_nonneg_right (rankHol_bound w (hy j).le) (orbit_nonneg hq y)

#print axioms rank_integral
end Helson
