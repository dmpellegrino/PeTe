import BergmanSpectrum
noncomputable section
namespace Helson
open MeasureTheory Real UnitAddTorus
attribute [local instance] Real.fact_zero_lt_one
local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)
variable {n : ℕ} {p s : ℝ} {B : (Fin n → ℂ) → ℂ}

def sliceBand (s : ℝ) (j : Fin n) (cb : Continuous B) (y : Fin n → ℂ) :=
  bandEnergy s j (torusLp (phaseSlice cb y))
def diskBand (p s : ℝ) (j : Fin n) (cb : Continuous B) :=
  ∫ y, sliceBand s j cb y ∂bergmanLaw n p

theorem band_meas (hs : 0 < s) (j : Fin n) (cb : Continuous B) :
    Measurable (sliceBand s j cb) := by
  let F := fun (k : Mode n) (y : Fin n → ℂ) =>
    damping s (k j)*‖mFourierCoeff (phaseSlice cb y) k‖^2
  have mf (k : Mode n) : Measurable (F k) := by
    let T := fun (y : Fin n → ℂ) (x : Phase n) => mFourier (-k) x • B (phaseSpin x y)
    have ht : Continuous T.uncurry :=
      ((mFourier (-k)).continuous.comp continuous_snd).smul
        (cb.comp (phase_cont.comp continuous_swap))
    have hm : Measurable (fun y => mFourierCoeff (phaseSlice cb y) k) :=
      ht.stronglyMeasurable.integral_prod_right.measurable
    exact measurable_const.mul (hm.norm.pow_const 2)
  apply measurable_of_tendsto_metrizable' (f := fun S : Finset (Mode n) => fun y => ∑ k ∈ S, F k y)
    Filter.atTop (fun S => Finset.measurable_sum S fun k _ => mf k)
  apply tendsto_pi_nhds.mpr
  intro y
  have h := (spectral_sum (d := fun k : Mode n => damping s (k j))
    (fun k => ⟨(damping_bounds hs.le _).1,(damping_bounds hs.le _).2.1⟩)
    (torusLp (phaseSlice cb y))).1.hasSum
  simp_rw [torusLp,mFourierCoeff_toLp] at h
  unfold sliceBand bandEnergy torusLp
  simp_rw [mFourierCoeff_toLp]
  exact h

theorem phase_norm (hp : 1 < p) (cb : Continuous B) :
    let N := fun y => ∫ x : Phase n, ‖B (phaseSpin x y)‖^2
    Integrable N (bergmanLaw n p) ∧
    (∫ y, N y ∂bergmanLaw n p) = ∫ y, ‖B y‖^2 ∂bergmanLaw n p := by
  letI := bergman_law_probability n hp
  let μ := bergmanLaw n p
  let f := fun y => ‖B y‖^2
  let G := fun (x : Phase n) y => f (phaseSpin x y)
  have hi := joint_cont_integrable hp (cb.norm.pow 2)
  have he (x : Phase n) : (∫ y, G x y ∂μ) = ∫ y, f y ∂μ := by
    have h := integral_map (phase_bergman hp x).measurable.aemeasurable
      (show AEStronglyMeasurable f (Measure.map (phaseSpin x) μ) from
        (cb.norm.pow 2).aestronglyMeasurable)
    rw [(phase_bergman hp x).map_eq] at h
    exact h.symm
  have hG : Integrable G.uncurry (volume.prod μ) := by
    have cg : Continuous G.uncurry := (cb.norm.pow 2).comp phase_cont
    apply (integrable_prod_iff cg.aestronglyMeasurable).mpr
    refine ⟨Filter.Eventually.of_forall fun x =>
      ((phase_bergman hp x).integrable_comp hi.aestronglyMeasurable).mpr hi,?_⟩
    change Integrable (fun x => ∫ y, ‖G x y‖ ∂μ) volume
    have hn (x y) : ‖G x y‖ = G x y := Real.norm_of_nonneg (sq_nonneg _)
    simp_rw [hn,he]
    exact integrable_const _
  have h := integral_integral_swap (f := G) hG
  simp_rw [he] at h
  refine ⟨hG.integral_prod_right,?_⟩
  simpa [Measure.real] using h.symm

theorem band_int (hp : 1 < p) (hs : 0 < s) (j : Fin n) (cb : Continuous B) :
    Integrable (sliceBand s j cb) (bergmanLaw n p) := by
  apply (phase_norm hp cb).1.mono' (band_meas hs j cb).aestronglyMeasurable
  filter_upwards with y
  have h := (spectral_sum (d := fun k : Mode n => damping s (k j))
    (fun k => ⟨(damping_bounds hs.le _).1,(damping_bounds hs.le _).2.1⟩)
    (torusLp (phaseSlice cb y))).2
  have hn : 0 ≤ sliceBand s j cb y :=
    tsum_nonneg fun k => mul_nonneg (damping_bounds hs.le _).1 (sq_nonneg _)
  rw [Real.norm_of_nonneg hn]
  refine h.trans_eq (integral_congr_ae ?_)
  filter_upwards [(phaseSlice cb y).coeFn_toLp (p := 2) (𝕜 := ℂ) volume] with x hx
  rw [torusLp,hx]
  rfl

#print axioms band_int

theorem disk_difference (hp : 1 < p) (hs : 0 < s) (cb : Continuous B) :
    spinEnergy p s B ≤ ∑ j, diskBand p s j cb := by
  have hi (j : Fin n) (_ : j ∈ Finset.univ) := band_int hp hs j cb
  rw [(spin_spectrum hp hs cb).2]
  unfold diskBand
  rw [← integral_finset_sum _ hi]
  exact integral_mono (spin_spectrum hp hs cb).1 (integrable_finset_sum _ hi)
    (fun y => (torus_difference hs.le (torusLp (phaseSlice cb y))).trans (min_le_right _ _))

theorem disk_split {d : ℝ} (hp : 1 < p) (hs : 0 < s) (hd : 0 < d)
    {G P : (Fin n → ℂ) → ℂ} (cg : Continuous G) (cp : Continuous P) :
    spinEnergy p s G ≤ (1+d)*(∫ y, ‖G y-P y‖^2 ∂bergmanLaw n p) +
      (1+d⁻¹)*(∑ j, diskBand p s j cp) := by
  have hi (j : Fin n) (_ : j ∈ Finset.univ) := band_int hp hs j cp
  have hn := phase_norm hp (cg.sub cp)
  have eq (y) : (∫ x, ‖(torusLp (phaseSlice cg y) - torusLp (phaseSlice cp y) : AngleL2 n) x‖^2) =
      ∫ x : Phase n, ‖G (phaseSpin x y)-P (phaseSpin x y)‖^2 := by
    let f := phaseSlice cg y - phaseSlice cp y
    have he : torusLp (phaseSlice cg y) - torusLp (phaseSlice cp y) = torusLp f :=
      (map_sub (ContinuousMap.toLp 2 volume ℂ) _ _).symm
    rw [he]
    apply integral_congr_ae
    filter_upwards [f.coeFn_toLp (p := 2) (𝕜 := ℂ) volume] with x hx
    rw [torusLp,hx]
    rfl
  rw [(spin_spectrum hp hs cg).2,← hn.2]
  unfold diskBand
  rw [← integral_finset_sum _ hi,← integral_const_mul,← integral_const_mul,
    ← integral_add (hn.1.const_mul _) ((integrable_finset_sum _ hi).const_mul _)]
  apply integral_mono (spin_spectrum hp hs cg).1
    ((hn.1.const_mul _).add ((integrable_finset_sum _ hi).const_mul _))
  intro y
  have h := torus_split hs.le hd (torusLp (phaseSlice cg y)) (torusLp (phaseSlice cp y))
  rw [eq] at h
  exact h

#print axioms disk_difference
#print axioms disk_split
end Helson
