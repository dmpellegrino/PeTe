import AngularMultiplier
noncomputable section
namespace Helson
open Real

def clock (H x : ℝ) := H+x+4*log (1+x)
def clockCost (d : ℝ) := 32*log (32/d)
def clockRank (x : ℝ) := max 0 (x-20*log (1+x))

theorem clock_log {d x : ℝ} (hd : 0 < d) (hu : d ≤ 1/10) (hx : 0 ≤ x) :
    32*log (1+x)-d*x ≤ clockCost d := by
  have h := log_le_sub_one_of_pos (show 0 < (1+x)/(32/d) by positivity)
  rw [log_div (by positivity) (by positivity),div_div_eq_mul_div] at h
  unfold clockCost
  linarith

theorem clock_bound {d x : ℝ} (hd : 0 < d) (hu : d ≤ 1/10) (hx : 0 ≤ x) (H : ℝ) :
    clock H x ≤ H+clockCost d+(1+2*d)*x ∧
    clock H x ≤ H+clockCost d+(1+2*d)*clockRank x := by
  have h := clock_log hd hu hx
  have hl := log_nonneg (show 1 ≤ 1+x by linarith)
  unfold clock clockRank
  constructor
  · nlinarith
  refine le_trans ?_ (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (le_max_right 0 (x-20*log (1+x))) (by positivity : 0 ≤ 1+2*d)))
  nlinarith [mul_le_mul_of_nonneg_right hu hl]

theorem clock_eq {R : ℝ} (hr : 1 ≤ R) (H : ℝ) :
    clock H (log R) = H+log (cutoff R) := by
  have hp := zero_lt_one.trans_le hr
  have hl := log_nonneg hr
  rw [clock,cutoff,log_mul hp.ne' (by positivity),log_pow]
  norm_num
  ring

theorem clock_mono (H : ℝ) {x y : ℝ} (hx : 0 ≤ x) (h : x ≤ y) :
    clock H x ≤ clock H y := by
  have e := log_le_log (show 0 < 1+x by positivity) (show 1+x ≤ 1+y by linarith)
  unfold clock
  linarith

theorem clock_cancel {ε κ A W C D M : ℝ} (he : 0 < ε) (hu : ε ≤ 1) (hk : 1+ε ≤ κ)
    (ha : A/2 ≤ W) (hc : 0 ≤ C) (hd : 0 ≤ D)
    (hm : M ≤ (1+ε/10)*(C+(1+2*(ε/10))*(W-A/2))+D) :
    (2/κ)*M+A ≤ 2*W+2*C+2*D := by
  have hp : 0 < κ := by linarith
  have h : (1+ε/10)*(1+2*(ε/10)) ≤ κ := by nlinarith
  rw [div_mul_eq_mul_div,← le_sub_iff_add_le,div_le_iff₀ hp]
  linarith only [hm,mul_le_mul_of_nonneg_right h (sub_nonneg.mpr ha),
    mul_le_mul_of_nonneg_right (show 1+ε/10 ≤ κ by linarith) hc,
    mul_le_mul_of_nonneg_right (show 1 ≤ κ by linarith) hd]

#print axioms clock_bound
#print axioms clock_cancel
end Helson
