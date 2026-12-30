import MeasurableSpin
noncomputable section
namespace Helson
open MeasureTheory Real UnitAddTorus
attribute [local instance] Real.fact_zero_lt_one
local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)
variable {n : ℕ} {p s : ℝ} {B : (Fin n → ℂ) → ℂ}

def coordEnergy (p s : ℝ) (j : Fin n) (B : (Fin n → ℂ) → ℂ) :=
  ∫ y, sliceForm (fun k => damping s (k j)) B y ∂bergmanLaw n p

theorem sliceForm_int (hp : 1 < p) (mb : Measurable B)
    (ib : Integrable (fun y => ‖B y‖^2) (bergmanLaw n p))
    {d : Mode n → ℝ} (hd : ∀ k, 0 ≤ d k ∧ d k ≤ 1) :
    Integrable (sliceForm d B) (bergmanLaw n p) := by
  let F := fun (k : Mode n) (y : Fin n → ℂ) =>
    d k*‖mFourierCoeff (rawSlice B y) k‖^2
  have mf (k : Mode n) : Measurable (F k) := by
    let T := fun (y : Fin n → ℂ) (x : Phase n) => mFourier (-k) x • B (phaseSpin x y)
    have ht : Measurable T.uncurry :=
      ((mFourier (-k)).continuous.measurable.comp measurable_snd).smul
        (mb.comp (phase_cont.measurable.comp measurable_swap))
    have hm : Measurable (fun y => mFourierCoeff (rawSlice B y) k) :=
      ht.stronglyMeasurable.integral_prod_right.measurable
    exact measurable_const.mul (hm.norm.pow_const 2)
  have hn := raw_norm hp mb ib
  have hm : AEMeasurable (sliceForm d B) (bergmanLaw n p) := by
    apply aemeasurable_of_tendsto_metrizable_ae
      (f := fun S : Finset (Mode n) => fun y => ∑ k ∈ S, F k y)
      Filter.atTop (fun S => (Finset.measurable_sum S fun k _ => mf k).aemeasurable)
    filter_upwards [hn.1] with y hy
    have h := (spectral_sum hd (hy.toLp _)).1.hasSum
    simp_rw [phase_coeff hy] at h
    exact h
  apply hn.2.1.mono' hm.aestronglyMeasurable
  filter_upwards [hn.1] with y hy
  have h := (spectral_sum hd (hy.toLp _)).2
  simp_rw [phase_coeff hy] at h
  rw [Real.norm_of_nonneg (show 0 ≤ sliceForm d B y from
    tsum_nonneg fun k => mul_nonneg (hd k).1 (sq_nonneg _))]
  refine h.trans_eq (integral_congr_ae ?_)
  filter_upwards [hy.coeFn_toLp] with x hx
  rw [hx]
  rfl

theorem raw_disk_split {d : ℝ} (hp : 1 < p) (hs : 0 < s) (hd : 0 < d)
    {G P : (Fin n → ℂ) → ℂ} (mg : Measurable G) (mp : Measurable P)
    (ig : Integrable (fun y => ‖G y‖^2) (bergmanLaw n p))
    (ip : Integrable (fun y => ‖P y‖^2) (bergmanLaw n p)) :
    spinEnergy p s G ≤ (1+d)*(∫ y, ‖G y-P y‖^2 ∂bergmanLaw n p) +
      (1+d⁻¹)*(∑ j, coordEnergy p s j P) := by
  have hi (j : Fin n) (_ : j ∈ Finset.univ) := sliceForm_int hp mp ip
    (d := fun k => damping s (k j))
    (fun k => ⟨(damping_bounds hs.le _).1,(damping_bounds hs.le _).2.1⟩)
  have isub : Integrable (fun y => ‖G y - P y‖^2) (bergmanLaw n p) :=
    (memLp_two_iff_integrable_sq_norm (mg.sub mp).aestronglyMeasurable).mp
      (((memLp_two_iff_integrable_sq_norm mg.aestronglyMeasurable).mpr ig).sub
        ((memLp_two_iff_integrable_sq_norm mp.aestronglyMeasurable).mpr ip))
  have hn := (raw_norm hp (mg.sub mp) isub).2
  rw [(raw_spectrum hp hs mg ig).2,← hn.2]
  unfold coordEnergy
  rw [← integral_finset_sum _ hi,← integral_const_mul,← integral_const_mul,
    ← integral_add (hn.1.const_mul _) ((integrable_finset_sum _ hi).const_mul _)]
  apply integral_mono_ae (raw_spectrum hp hs mg ig).1
    ((hn.1.const_mul _).add ((integrable_finset_sum _ hi).const_mul _))
  filter_upwards [(raw_norm hp mg ig).1,(raw_norm hp mp ip).1] with y a b
  have h := torus_split hs.le hd (a.toLp _) (b.toLp _)
  have eq : (∫ x, ‖(a.toLp _ - b.toLp _ : AngleL2 n) x‖^2) =
      ∫ x : Phase n, ‖G (phaseSpin x y)-P (phaseSpin x y)‖^2 := by
    rw [← MemLp.toLp_sub]
    apply integral_congr_ae
    filter_upwards [(a.sub b).coeFn_toLp] with x hx
    rw [hx]
    rfl
  rw [eq] at h
  simp_rw [torusEnergy,bandEnergy,phase_coeff a,phase_coeff b] at h
  exact h

#print axioms raw_disk_split
end Helson
