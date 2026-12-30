import PolynomialProjection
noncomputable section
namespace Helson.ClockData
open MeasureTheory Real Set
variable {n : ℕ} {p : ℝ} (a : ClockData n p)

def radialMoment (i : Fin (n+1)) (W : (Fin (n+1) → ℂ) → ℝ)
    (y : Fin (n+1) → ℂ) := (1-‖y i‖^2)*W y

theorem remainder_radial (hp : 1 < p) (hH : 0 ≤ a.H) (G : DiskHilbert (n+1) p)
    (i : Fin (n+1)) {W : (Fin (n+1) → ℂ) → ℝ} (mw : Measurable W)
    (hw : ∀ y, 0 ≤ W y) (hi : Integrable (radialMoment i W) (bergmanLaw (n+1) p))
    (he : ∀ t ≥ a.start, a.remainderEnergy hp G i t ≤ exp (-t) *
      ∫ y in {y : Fin (n+1) → ℂ | y i ∈ a.innerSet t}, W y ∂bergmanLaw (n+1) p) :
    (∫ t in Ici a.start, a.remainderEnergy hp G i t) ≤
      ∫ y, radialMoment i W y ∂bergmanLaw (n+1) p := by
  letI := bergman_law_probability (n+1) hp
  let μ := bergmanLaw (n+1) p
  let D := fun y : Fin (n+1) → ℂ => a.depth (y i)
  have md : Measurable D := a.depth_meas.comp (measurable_pi_apply i)
  let F := fun y => exp (-(max (D y) a.start))*W y
  have mf : Measurable F := ((md.max measurable_const).neg.exp).mul mw
  have hf : F ≤ᵐ[μ] radialMoment i W := by
    filter_upwards [interior_ae (n+1) hp] with y hy
    exact mul_le_mul_of_nonneg_right (radial_decay hH (hy i)) (hw y)
  have hfi : Integrable F μ := by
    apply hi.mono' mf.aestronglyMeasurable
    filter_upwards [hf] with y he'
    rw [Real.norm_of_nonneg (show 0 ≤ F y from mul_nonneg (exp_pos _).le (hw y))]
    exact he'
  obtain ⟨hg,eq⟩ := radial_time a.start md mw hw hfi
  refine le_trans ?_ (integral_mono_ae hfi hi hf)
  change _ ≤ ∫ y, exp (-(max (D y) a.start))*W y ∂μ
  rw [← eq]
  apply integral_mono_of_nonneg (Filter.Eventually.of_forall fun t =>
    show 0 ≤ a.remainderEnergy hp G i t from coord_nonneg hp (exp_pos _) i _) hg
  filter_upwards [ae_restrict_mem measurableSet_Ici] with t ht
  refine (he t ht).trans_eq ?_
  rw [← integral_const_mul,← integral_indicator
    (show MeasurableSet {y : Fin (n+1) → ℂ | y i ∈ a.innerSet t} from
      (a.inner_meas t).preimage (measurable_pi_apply i))]
  simp only [indicator,mem_setOf_eq,innerSet,D,μ]

theorem remainder_uniform (hp : 1 < p) (hH : 0 ≤ a.H) (G : DiskHilbert (n+1) p)
    {W : Fin (n+1) → (Fin (n+1) → ℂ) → ℝ}
    (mw : ∀ i, Measurable (W i)) (hw : ∀ i y, 0 ≤ W i y)
    (hi : ∀ i, Integrable (radialMoment i (W i)) (bergmanLaw (n+1) p))
    (he : ∀ i t, a.start ≤ t → a.remainderEnergy hp G i t ≤ exp (-t) *
      ∫ y in {y : Fin (n+1) → ℂ | y i ∈ a.innerSet t}, W i y ∂bergmanLaw (n+1) p)
    {C L : ℝ} {δ : Fin (n+1) → ℝ} (hc : 0 ≤ C)
    (hm : ∀ i, (∫ y, radialMoment i (W i) y ∂bergmanLaw (n+1) p) ≤ C * δ i / (p-1))
    (hl : ∑ i, δ i ≤ L) :
    (∑ i, ∫ t in Ici a.start, a.remainderEnergy hp G i t) ≤ C * L / (p-1) := by
  calc
    _ ≤ ∑ i, C * δ i / (p-1) := Finset.sum_le_sum fun i _ =>
      (a.remainder_radial hp hH G i (mw i) (hw i) (hi i) (he i)).trans (hm i)
    _ ≤ _ := by
      rw [← Finset.sum_div,← Finset.mul_sum]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hl hc) (sub_nonneg.mpr hp.le)

#print axioms remainder_uniform
end Helson.ClockData
