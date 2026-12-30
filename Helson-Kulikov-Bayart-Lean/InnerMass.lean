import PolynomialEarly
noncomputable section
namespace Helson.ClockData
open MeasureTheory Real Set
open scoped ComplexConjugate
variable {n : ℕ} {p κ : ℝ} (a : ClockData n p)

theorem inner_depth {X : ℝ} (hX : 0 ≤ X) {z : ℂ}
    (hz : z ∈ a.innerSet (clock a.H X)) : radialDepth z ≤ X := by
  change clock a.H (radialDepth z) ≤ clock a.H X at hz
  by_contra! h
  have hl := log_le_log (show 0 < 1+X by positivity) (add_le_add_left h.le 1)
  unfold clock at hz
  linarith

theorem inner_mass (hp : 1 < p) (hk : 1 < κ) (i : Fin (n+1)) (hw : ‖a.w i‖ < 1)
    (hb : a.B i = concreteKernel hp hk hw) {X : ℝ} (hX : 0 ≤ X) :
    ‖cutMap (a.inner_meas (clock a.H X)) (a.B i)‖^2 ≤ exp (X-log (diskK a.w i)) := by
  letI := bergman_probability hp
  let w := a.w i
  let S := a.innerSet (clock a.H X)
  let A := fun z => phi w z * conj w
  have dA : DifferentiableOn ℂ A (Metric.closedBall 0 1) := by
    unfold A phi
    refine (DifferentiableOn.div (by fun_prop) (by fun_prop) ?_).mul (differentiableOn_const _)
    intro z hz
    rw [Metric.mem_closedBall,dist_zero_right] at hz
    exact phi_denom hw hz
  have hA : (A 0).re = ‖w‖^2 := by
    simp only [A,phi,mul_zero,add_zero,div_one,Complex.mul_conj,Complex.ofReal_re,Complex.normSq_eq_norm_sq]
  have ia : Integrable (fun z => (A z).re) (bergman p) :=
    (disk_cont_integrable hp dA.continuousOn).re
  have he : ‖cutMap (a.inner_meas (clock a.H X)) (a.B i)‖^2 =
      ∫ z, S.indicator (fun _ => (1:ℝ)) (phi w z) ∂bergman p := by
    rw [hb,lp_sq_integral]
    refine (integral_congr_ae (g := fun z => S.indicator (fun _ => (1:ℝ)) z * jac (-w) z ^ p) ?_).trans ?_
    · filter_upwards [mask_ae (a.inner_meas (clock a.H X)) (concreteKernel hp hk hw),
        concrete_kernel_density hp hk hw] with z hz hd
      rw [hz]
      by_cases h : z ∈ S <;> simp [S] at h ⊢ <;> simp [h,hd,w]
    rw [phi_bergman hp hw]
    apply integral_congr_ae
    filter_upwards [disk_interior hp] with z hz
    rw [smul_eq_mul,mul_left_comm,kernel_cancel p hw hz,mul_one]
  rw [he]
  have hi := ((integrable_const (μ := bergman p) (1+‖w‖^2)).sub (ia.const_mul 2)).const_mul (exp X)
  refine (integral_mono_of_nonneg ?_ hi ?_).trans_eq ?_
  · filter_upwards with z
    exact indicator_nonneg (fun _ _ => zero_le_one) _
  · filter_upwards [disk_interior hp] with z hz
    have hu := phi_open hw hz
    have hn : 0 < 1-‖phi w z‖^2 := by nlinarith [norm_nonneg (phi w z)]
    have hg := sq_nonneg ‖phi w z - w‖
    rw [Complex.sq_norm,Complex.normSq_sub,Complex.normSq_eq_norm_sq,Complex.normSq_eq_norm_sq] at hg
    have hh : 1-‖phi w z‖^2 ≤ 1+‖w‖^2 - 2*(A z).re := by unfold A; linarith
    apply le_trans _ (mul_le_mul_of_nonneg_left hh (exp_pos X).le)
    by_cases h : phi w z ∈ S
    · rw [indicator_of_mem h]
      have hd := a.inner_depth hX h
      rw [depth_formula hu] at hd
      rw [← exp_log hn,← exp_add]
      exact one_le_exp_iff.mpr (by linarith)
    · rw [indicator_of_not_mem h]
      exact mul_nonneg (exp_pos _).le hn.le
  · simp only [Pi.sub_apply]
    rw [integral_const_mul,integral_sub (integrable_const _) (ia.const_mul 2),integral_const_mul,
      disk_real_mean hp dA,hA,integral_const,measureReal_def,measure_univ,ENNReal.toReal_one,one_smul]
    have ht : 0 < 1-‖w‖^2 := by change ‖w‖ < 1 at hw; nlinarith [norm_nonneg w]
    change _ = exp (X - log ((1-‖w‖^2)⁻¹))
    rw [log_inv,sub_neg_eq_add,exp_add,exp_log ht]
    ring

theorem inner_norm (hp : 1 < p) (hk : 1 < κ) (i : Fin (n+1)) (hw : ‖a.w i‖ < 1)
    (hb : a.B i = concreteKernel hp hk hw) {X : ℝ} (hX : 0 ≤ X) :
    ‖cutMap (a.inner_meas (clock a.H X)) (a.B i)‖ ≤ exp ((X-log (diskK a.w i))/2) := by
  have h := a.inner_mass hp hk i hw hb hX
  have he (u : ℝ) : exp u = exp (u/2)^2 := by rw [sq,← exp_add]; ring_nf
  rw [he] at h
  exact le_of_sq_le_sq h (exp_pos _).le

#print axioms inner_norm
end Helson.ClockData
