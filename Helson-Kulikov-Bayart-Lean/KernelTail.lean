import KernelGain
import KernelMotion
noncomputable section
namespace Helson
open MeasureTheory Real
variable {p κ : ℝ} {w : ℂ}

theorem motion_gap (hp : 1 < p) (hk : p ≤ κ) (hu : κ ≤ 2)
    (hw : ‖w‖ < 1) (t : ℝ) :
    let K := (1-‖w‖^2)⁻¹
    oneGap (concreteKernel hp (hp.trans_le hk) hw) t ≤ 512*(K-1)*K*(1-cos t) := by
  intro K
  letI := bergman_probability hp
  let B := concreteKernel hp (hp.trans_le hk) hw
  let D := 8*‖w‖*K*‖1-Complex.exp (t*Complex.I)‖
  have hb : ‖B‖ = 1 := concrete_kernel_norm hp (hp.trans_le hk) hw
  have hB := concrete_kernel_ae hp (hp.trans_le hk) hw
  have hi := (memLp_two_iff_integrable_sq_norm (Lp.memLp B).aestronglyMeasurable).mp (Lp.memLp B)
  have ht := turn_bergman p t
  have hj : Integrable (fun z => ‖B (turn t z)‖^2) (bergman p) :=
    (ht.integrable_comp hi.aestronglyMeasurable).mpr hi
  have he : (∫ z, ‖B (turn t z)‖^2 ∂bergman p) = 1 := by
    have e : (∫ z, ‖oneTurn p t B z‖^2 ∂bergman p) = 1 := by
      rw [← lp_sq_integral,LinearIsometry.norm_map,hb,one_pow]
    refine Eq.trans ?_ e
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_compMeasurePreserving B ht] with z hz
    change oneTurn p t B z = B (turn t z) at hz
    rw [hz]
  rw [one_gap_formula hp]
  refine (integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => sq_nonneg _)
    ((hi.add hj).const_mul (2*D^2)) ?_).trans_eq ?_
  · filter_upwards [hB,ht.quasiMeasurePreserving.ae hB,disk_ae p] with z hz hz' h
    change ‖B z - B (turn t z)‖^2 ≤ 2*D^2*(‖B z‖^2+‖B (turn t z)‖^2)
    change B z = _ at hz
    change B (turn t z) = _ at hz'
    rw [hz,hz']
    refine (pow_le_pow_left₀ (norm_nonneg _) (kernel_motion hp hk hu hw h t) 2).trans ?_
    change (D*(_+_))^2 ≤ _
    rw [mul_pow]
    nlinarith only [mul_nonneg (sq_nonneg D)
      (sq_nonneg (‖rawKernel p κ w z‖ - ‖rawKernel p κ w (turn t z)‖))]
  · simp only [Pi.add_apply]
    rw [integral_const_mul,integral_add hi hj,he,← lp_sq_integral,hb]
    have e : ‖w‖^2*K = K-1 := by
      unfold K
      field_simp [show 1-‖w‖^2 ≠ 0 by nlinarith [norm_nonneg w]]
    unfold D
    rw [norm_sub_rev, mul_pow, chord_sq,← e]
    ring

#print axioms motion_gap
end Helson
end
noncomputable section
namespace Helson
open MeasureTheory Real Set
variable {n : ℕ} {p κ : ℝ}

theorem kernel_time_bound (hp : 1 < p) (hk : p ≤ κ) (hu : κ ≤ 2)
    (a : ClockData n p) (i : Fin (n+1)) (hw : ‖a.w i‖ < 1)
    (hb : a.B i = concreteKernel hp (hp.trans_le hk) hw)
    {T : ℝ} (ht : 0 ≤ T) :
    (∫ t in Ici T, a.kernelEnergy i t) ≤ 12288*exp (-T)*(diskK a.w i-1) := by
  let K := diskK a.w i
  have hK : 1 ≤ K :=
    (one_le_inv₀ (show 0 < 1-‖a.w i‖^2 by nlinarith [norm_nonneg (a.w i)])).mpr
      (by linarith [sq_nonneg ‖a.w i‖])
  rw [← restrict_Ioi_eq_restrict_Ici]
  have hm := (integrableOn_exp_neg_Ioi T).const_mul (24*512*(K-1))
  refine (integral_mono_of_nonneg
    (Filter.Eventually.of_forall fun t => show 0 ≤ a.kernelEnergy i t from one_nonneg _ _)
    hm ?_).trans_eq ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht'
    refine (a.kernel_mono hp i t).trans ?_
    rw [hb]
    exact energy_linear hp (exp_pos _) (exp_le_one_iff.mpr (neg_nonpos.mpr
      (ht.trans (le_of_lt ht')))) hK (by norm_num : (4:ℝ) ≤ 512) _
      (concrete_kernel_norm hp (hp.trans_le hk) hw) (motion_gap hp hk hu hw)
  · rw [integral_const_mul,integral_exp_neg_Ioi]
    unfold K
    ring

#print axioms kernel_time_bound

namespace ClockData
variable (a : ClockData n p)

theorem onset_nonneg (hr : 1 ≤ a.R) (hH : 0 ≤ a.H) (i : Fin (n+1)) :
    0 ≤ a.onset i := by
  refine le_trans ?_ (le_max_left _ _)
  rw [start,← clock_eq hr]
  exact le_trans (by simpa [clock] using hH) (clock_mono a.H le_rfl (log_nonneg hr))

theorem kernel_tail_sum (hp : 1 < p) (hk : p ≤ κ) (hu : κ ≤ 2)
    (hw : ∀ i, ‖a.w i‖ < 1) (hr : 1 ≤ a.R) (hH : 0 ≤ a.H)
    (he : scale (radii a.w) (diskK a.w) (1/a.R) = (log a.R)^4)
    (hb : ∀ i, a.B i = concreteKernel hp (hp.trans_le hk) (hw i)) :
    (∑ i, ∫ t in Ici (a.onset i), a.kernelEnergy i t) ≤ 24576*exp (-a.H) := by
  have h i := kernel_time_bound hp hk hu a i (hw i) (hb i) (a.onset_nonneg hr hH i)
  rw [show (24576:ℝ) = 12288+12288 by norm_num]
  apply kernel_ranks hw hr he _ (by norm_num) (by norm_num)
  · intro i _
    exact (h i).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (neg_le_neg (le_max_left _ _))) (by norm_num))
      (sub_nonneg.mpr (diskK_ge hw i)))
  · intro i _
    let K := diskK a.w i
    have hK : 1 ≤ K := diskK_ge hw i
    have hk0 := zero_lt_one.trans_le hK
    have hl := log_nonneg hK
    have he' : exp (-a.onset i) ≤ exp (-(a.H+log (cutoff K))) := by
      rw [← clock_eq hK]
      exact exp_le_exp.mpr (neg_le_neg (le_max_right _ _))
    refine (h i).trans ?_
    refine (mul_le_mul (mul_le_mul_of_nonneg_left he' (by norm_num : (0:ℝ) ≤ 12288))
      (show K-1 ≤ K by linarith) (sub_nonneg.mpr hK) (by positivity)).trans_eq ?_
    have hcut : 0 < cutoff K := by unfold cutoff; positivity
    rw [neg_add,exp_add,exp_neg (log _),exp_log hcut]
    change 12288*(exp (-a.H)*(cutoff K)⁻¹)*K = 12288*exp (-a.H)*(1/(1+log K)^4)
    unfold cutoff
    field_simp
    ring

#print axioms kernel_tail_sum
end ClockData
end Helson
