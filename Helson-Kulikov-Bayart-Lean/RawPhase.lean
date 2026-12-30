import DiskBands
noncomputable section
namespace Helson
open MeasureTheory Real UnitAddTorus AddCircle
open scoped ComplexConjugate
attribute [local instance] Real.fact_zero_lt_one
local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)
variable {n : ℕ} {s : ℝ}
theorem mode_translate_raw (f : Phase n → ℂ) (k : Mode n) (a : Phase n) :
    mFourierCoeff (fun x => f (x+a)) k = mFourier k a * mFourierCoeff f k := by
  unfold mFourierCoeff
  rw [← integral_add_right_eq_self (fun x => mFourier (-k) x • f x) a,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  rw [phase_add,mFourier_neg (x := a),smul_eq_mul,smul_eq_mul]
  have he : mFourier k a * conj (mFourier k a) = 1 := by
    rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,mode_norm]
    norm_num
  linear_combination -(mFourier (-k) x * f (x+a)) * he


variable {f : Phase n → ℂ}

theorem phase_coeff (hf : MemLp f 2 volume) (k : Mode n) :
    mFourierCoeff (hf.toLp f) k = mFourierCoeff f k := by
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp] with x hx
  rw [hx]

theorem phase_parseval (hf : MemLp f 2 volume) :
    HasSum (fun k : Mode n => ‖mFourierCoeff f k‖^2) (∫ x, ‖f x‖^2) := by
  have h := hasSum_sq_mFourierCoeff (d := Fin n) (hf.toLp f)
  simp_rw [phase_coeff hf] at h
  suffices e : (∫ x, ‖hf.toLp f x‖^2) = ∫ x, ‖f x‖^2 from e ▸ h
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp] with x hx
  rw [hx]

theorem phase_shift_sum (hf : MemLp f 2 volume) (a : Phase n) :
    HasSum (fun k : Mode n => ‖1-mFourier k a‖^2*‖mFourierCoeff f k‖^2)
      (∫ x, ‖f x - f (x+a)‖^2) := by
  let g := fun x => f (x+a)
  have hg : MemLp g 2 volume := hf.comp_measurePreserving (measurePreserving_add_right volume a)
  refine (phase_parseval (hf.sub hg)).congr_fun ?_
  intro k
  have he : mFourierCoeff (f-g) k = mFourierCoeff f k - mFourierCoeff g k := by
    rw [← phase_coeff (hf.sub hg),← phase_coeff hf,← phase_coeff hg,
      ← mFourierBasis_repr,← mFourierBasis_repr,← mFourierBasis_repr,MemLp.toLp_sub,map_sub]
    rfl
  rw [he,show mFourierCoeff g k = _ from mode_translate_raw f k a,← one_sub_mul,norm_mul,mul_pow]

def rawDiff (f : Phase n → ℂ) (t : Fin n → ℝ) :=
  ∫ x, ‖f x - f (x+angleVector t)‖^2

theorem raw_energy (hs : 0 < s) (hf : MemLp f 2 volume) :
    (∫ t, rawDiff f t ∂angleLaw n s) = 2*torusEnergy s (hf.toLp f) := by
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
    ⟨(damping_sum hs.le k).1,(damping_sum hs.le k).2.1⟩) (hf.toLp f)).1
  simp_rw [phase_coeff hf] at hb
  have hm : Summable (fun k => ∫ t, ‖F k t‖ ∂angleLaw n s) := by
    simp_rw [hn,he]
    exact hb.mul_left 2
  have eq (t) : rawDiff f t = ∑' k, F k t := (phase_shift_sum hf (angleVector t)).tsum_eq.symm
  simp_rw [eq]
  rw [← integral_tsum_of_summable_integral_norm hi hm]
  simp_rw [he,torusEnergy,phase_coeff hf,tsum_mul_left]

#print axioms raw_energy
end Helson
