import PolynomialProjection
noncomputable section
namespace Helson
open MeasureTheory Real
variable {p κ : ℝ} {w z : ℂ}

theorem depth_ratio (hw : ‖w‖ < 1) (hz : ‖z‖ < 1) :
    exp ((log ((1-‖w‖^2)⁻¹) - radialDepth (phi w z))/4) ≤
      2*(halfKernel w z).re := by
  have ht : 0 < 1-‖w‖^2 := by nlinarith [norm_nonneg w]
  have hw' : ‖-w‖ < 1 := by rwa [norm_neg]
  have hu := phi_open hw hz
  have hf : 0 < 1-‖phi w z‖^2 := by nlinarith [norm_nonneg (phi w z)]
  have hj := jac_pos hw' hu.le
  have he := phi_balance hw' hu.le
  rw [phi_left hw hz.le] at he
  have hb : jac (-w) (phi w z) ≤ (1-‖phi w z‖^2)⁻¹ := by
    rw [← one_div, le_div_iff₀ hf,← he]
    linarith [sq_nonneg ‖z‖]
  refine le_trans ?_ (ratio_quarter hw hz)
  rw [rpow_def_of_pos (div_pos (inv_pos.mpr ht) hj),log_div (inv_ne_zero ht.ne') hj.ne',
    depth_formula hu,exp_le_exp]
  have h := log_le_log hj hb
  rw [log_inv] at h
  linarith

theorem depth_scalar {k x b : ℝ} (hk : 0 ≤ k) (hx : 0 ≤ x)
    (hb : exp ((k-x)/4) ≤ b) :
    1 / (1+min x k)^8 ≤ (1 + 32^8*b) / (1+k)^8 := by
  have hm : 0 ≤ min x k := le_min hx hk
  have hb0 := (exp_pos _).le.trans hb
  rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  rcases le_total k x with h|h
  · rw [min_eq_right h]
    exact le_mul_of_one_le_left (by positivity) (le_add_of_nonneg_right (by positivity))
  rw [min_eq_left h]
  have he := add_one_le_exp ((k-x)/32)
  have he1 : 1 ≤ exp ((k-x)/32) := one_le_exp_iff.mpr (by linarith)
  have h1 : 1+k ≤ 32*exp ((k-x)/32)*(1+x) := by
    linarith [mul_le_mul_of_nonneg_right he1 hx]
  have h2 := pow_le_pow_left₀ (by positivity : 0 ≤ 1+k) h1 8
  rw [mul_pow,mul_pow,← Real.exp_nat_mul,show (↑(8:ℕ):ℝ)*((k-x)/32) = (k-x)/4 by norm_num; ring] at h2
  exact h2.trans (mul_le_mul_of_nonneg_right
    ((mul_le_mul_of_nonneg_left hb (by norm_num : (0:ℝ) ≤ 32^8)).trans
      (le_add_of_nonneg_left zero_le_one)) (by positivity))

theorem kernel_concentration (hp : 1 < p) (hk : 1 < κ) (hw : ‖w‖ < 1) :
    let k := log ((1-‖w‖^2)⁻¹)
    (∫ z, (1 / (1+min (radialDepth z) k)^8) * ‖concreteKernel hp hk hw z‖^2 ∂bergman p)
      ≤ (1 + 32^8*2) / (1+k)^8 := by
  intro k
  letI := bergman_probability hp
  have ht : 0 < 1-‖w‖^2 := by nlinarith [norm_nonneg w]
  have hn : 0 ≤ k := log_nonneg (by
    rw [← one_div,le_div_iff₀ ht]
    linarith [sq_nonneg ‖w‖])
  let f := fun z => 1 / (1+min (radialDepth z) k)^8
  have he : (∫ z, f z * ‖concreteKernel hp hk hw z‖^2 ∂bergman p) =
      ∫ z, f (phi w z) ∂bergman p := by
    refine (integral_congr_ae (g := fun z => f z * jac (-w) z ^ p) ?_).trans ?_
    · filter_upwards [concrete_kernel_density hp hk hw] with z hz
      rw [hz]
    rw [phi_bergman hp hw]
    apply integral_congr_ae
    filter_upwards [disk_interior hp] with z hz
    rw [smul_eq_mul,mul_left_comm,kernel_cancel p hw hz,mul_one]
  change (∫ z, f z * ‖concreteKernel hp hk hw z‖^2 ∂bergman p) ≤ _
  rw [he]
  obtain ⟨hi,hm⟩ := half_mean hp hw
  have h := (hi.const_mul 2).const_mul ((32:ℝ)^8)
  have h1 := (integrable_const (μ := bergman p) (1:ℝ)).add h
  refine (integral_mono_of_nonneg ?_ (h1.div_const ((1+k)^8)) ?_).trans_eq ?_
  · filter_upwards with z
    unfold f
    positivity
  · filter_upwards [disk_interior hp] with z hz
    exact depth_scalar hn (le_max_left _ _) (depth_ratio hw hz)
  · simp only [Pi.add_apply]
    rw [integral_div,integral_add (integrable_const _) h,integral_const_mul,
      integral_const_mul,hm,integral_const,measureReal_def,measure_univ,ENNReal.toReal_one,one_smul,mul_one]

#print axioms kernel_concentration
end Helson
