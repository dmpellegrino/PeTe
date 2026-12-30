import ClosedTailOrder

noncomputable section
namespace Helson
open MeasureTheory

theorem truncated_tails {p : ℝ} (hp : 1 < p) {f : ℂ → ℝ} (cf : Continuous f)
    {a b r : ℝ} (ha : 0 < a) (hab : a < b) (hr : 0 < r)
    {g : ℂ → ℝ} (cg : Continuous g)
    (lo : ∀ z, ‖z‖ < 1 → diskV p z * f z ≤ a → g z = 0)
    (hi : ∀ z, ‖z‖ < 1 → b ≤ diskV p z * f z → g z = r) :
    closedTail (fun z => diskV p z * f z) b ≤ closedTail g r ∧
    layerTail g 0 ≤ closedTail (fun z => diskV p z * f z) a := by
  let u := fun z => diskV p z * f z
  have mu : Measurable u := by
    unfold u diskV
    exact Measurable.mul (by fun_prop) cf.measurable
  have hd : ∀ᵐ z ∂diskArea, ‖z‖ < 1 := by
    rw [diskArea_open]
    filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with z hz
    rwa [Metric.mem_ball, dist_zero_right] at hz
  have hw (z : ℂ) : 0 ≤ tauWeight z := by unfold tauWeight; positivity
  have hpos (z : ℂ) (hz : ‖z‖ < 1) (h : 0 < g z) : a ≤ u z := by
    by_contra! hlt
    exact h.ne' (lo z hz hlt.le)
  have it {t : ℝ} (ht : 0 < t) :
      Integrable (fun z => if t ≤ u z then tauWeight z else 0) diskArea :=
    positive_level_integrable (weighted_integrable hp cf) ht
      (measurableSet_le measurable_const mu) (fun _ hz => hz)
  have dom (P : ℂ → Prop) [DecidablePred P] (mp : MeasurableSet {z | P z})
      (hP : ∀ z, P z → 0 < g z) :
      Integrable (fun z => if P z then tauWeight z else 0) diskArea := by
    apply (it ha).mono' (Measurable.ite mp
      (show Measurable tauWeight by unfold tauWeight; fun_prop) measurable_const).aestronglyMeasurable
    filter_upwards [hd] with z hz
    by_cases h : P z
    · rw [if_pos h, if_pos (hpos z hz (hP z h)), Real.norm_eq_abs, abs_of_nonneg (hw z)]
    rw [if_neg h, norm_zero]
    split
    · exact hw z
    · exact le_rfl
  have ir : Integrable (fun z => if r ≤ g z then tauWeight z else 0) diskArea :=
    dom _ (measurableSet_le measurable_const cg.measurable) (fun _ h => hr.trans_le h)
  have i0 : Integrable (fun z => if 0 < g z then tauWeight z else 0) diskArea :=
    dom _ (measurableSet_lt measurable_const cg.measurable) (fun _ h => h)
  constructor
  · apply integral_mono_ae (it (ha.trans hab)) ir
    filter_upwards [hd] with z hz
    by_cases h : b ≤ u z
    · rw [if_pos h, if_pos (hi z hz h).ge]
    rw [if_neg h]
    split
    · exact hw z
    · exact le_rfl
  apply integral_mono_ae i0 (it ha)
  filter_upwards [hd] with z hz
  by_cases h : 0 < g z
  · rw [if_pos h, if_pos (hpos z hz h)]
  rw [if_neg h]
  split
  · exact hw z
  · exact le_rfl

#print axioms truncated_tails
end Helson
