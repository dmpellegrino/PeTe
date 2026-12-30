import PoissonModes
noncomputable section
namespace Helson
open MeasureTheory Real UnitAddTorus
attribute [local instance] Real.fact_zero_lt_one
local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)
variable {n : ℕ} {s : ℝ}

def phaseDiff (f : C(Phase n,ℂ)) (t : Fin n → ℝ) :=
  ∫ x, ‖f x - f (x+angleVector t)‖^2

theorem phase_energy (hs : 0 < s) (f : C(Phase n,ℂ)) :
    (∫ t, phaseDiff f t ∂angleLaw n s) = 2*torusEnergy s (torusLp f) := by
  letI := angle_law_probability n hs
  let F := fun (k : Mode n) (t : Fin n → ℝ) =>
    ‖1-mFourier k (angleVector t)‖^2*‖mFourierCoeff f k‖^2
  have hi (k) : Integrable (F k) (angleLaw n s) := by
    have hc : Continuous (F k) :=
      (((continuous_const.sub (mode_cont k)).norm.pow 2).mul continuous_const)
    refine (integrable_const (4*‖mFourierCoeff f k‖^2)).mono' hc.aestronglyMeasurable ?_
    filter_upwards with t
    have h := norm_sub_le (1:ℂ) (mFourier k (angleVector t))
    rw [norm_one,mode_norm] at h
    unfold F
    rw [Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_right (by nlinarith [norm_nonneg (1-mFourier k (angleVector t))])
      (sq_nonneg _)
  have he (k) : (∫ t, F k t ∂angleLaw n s) =
      2*(jointDamping s k*‖mFourierCoeff f k‖^2) := by
    unfold F
    rw [integral_mul_const,mode_avg hs,mul_assoc]
  have hn (k t) : ‖F k t‖ = F k t := Real.norm_of_nonneg (by unfold F; positivity)
  have hb := (spectral_sum (d := jointDamping s) (fun k =>
    ⟨(damping_sum hs.le k).1,(damping_sum hs.le k).2.1⟩) (torusLp f)).1
  simp_rw [torusLp,mFourierCoeff_toLp] at hb
  have hm : Summable (fun k => ∫ t, ‖F k t‖ ∂angleLaw n s) := by
    simp_rw [hn,he]
    exact hb.mul_left 2
  have eq (t) : phaseDiff f t = ∑' k, F k t := (shift_parseval f (angleVector t)).tsum_eq.symm
  simp_rw [eq]
  rw [← integral_tsum_of_summable_integral_norm hi hm]
  simp_rw [he,torusEnergy,torusLp,mFourierCoeff_toLp,tsum_mul_left]

#print axioms phase_energy
end Helson
