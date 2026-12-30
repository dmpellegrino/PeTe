import PolynomialEarly
noncomputable section
namespace Helson
open MeasureTheory Real Set

def envelopeConstant : ℝ := 10^5

theorem envelopeConstant_pos : 0 < envelopeConstant := by
  unfold envelopeConstant
  positivity

theorem clock_envelope (H : ℝ) {x k : ℝ} (hx : 0 ≤ x) (hk : x ≤ k) :
    exp (-(clock H x))*exp x*exp ((x-k)/2) ≤
      envelopeConstant * exp (-H) * (1/(1+k)^4) * exp ((clock H x - clock H k)/20) := by
  have hk0 := hx.trans hk
  have hd := sub_nonneg.mpr hk
  have h1 := log_le_log (show 0 < 1+k by positivity)
    (show 1+k ≤ (1+x)*(1+(k-x)) by nlinarith [mul_nonneg hx hd])
  rw [log_mul (by positivity) (by positivity)] at h1
  have h2 := log_le_sub_one_of_pos (show 0 < (1+(k-x))/10 by positivity)
  rw [log_div (by positivity) (by norm_num)] at h2
  have h3 := log_nonneg (show (1:ℝ) ≤ 10 by norm_num)
  unfold envelopeConstant
  rw [← log_le_log_iff (by positivity) (by positivity),
    log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity),log_div one_ne_zero (by positivity),
    log_one,log_pow,log_pow]
  simp only [log_exp,clock]
  norm_num
  linarith

theorem envelope_integral (T u : ℝ) :
    IntegrableOn (fun t => exp ((t-u)/20)) (Ico T u) ∧
      (∫ t in Ico T u, exp ((t-u)/20)) ≤ 20 := by
  have ha : (0:ℝ) < 1/20 := by norm_num
  have eq : (fun t : ℝ => exp ((t-u)/20)) =
      fun t => exp (-(1/20)*u)*exp ((1/20)*t) := by
    funext t
    rw [← exp_add]
    congr 1
    ring
  have h : IntegrableOn (fun t => exp ((t-u)/20)) (Iic u) := by
    rw [eq]
    exact (integrableOn_exp_mul_Iic ha u).const_mul _
  have hs : Ico T u ⊆ Iic u := fun _ ht => ht.2.le
  refine ⟨h.mono_set hs,?_⟩
  refine (setIntegral_mono_set h (Filter.Eventually.of_forall fun _ => (exp_pos _).le)
    (Filter.Eventually.of_forall fun _ => @hs _)).trans_eq ?_
  rw [eq,integral_const_mul,integral_exp_mul_Iic ha,← mul_div_assoc,← exp_add,
    neg_mul,neg_add_cancel,exp_zero]
  norm_num

#print axioms clock_envelope
#print axioms envelope_integral
end Helson
