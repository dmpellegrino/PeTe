import ClosedLayers
import RealMean
import PositiveScale

noncomputable section
namespace Helson
open MeasureTheory

theorem closedTail_nonneg (u : ℂ → ℝ) (x : ℝ) : 0 ≤ closedTail u x := by
  apply integral_nonneg
  intro z
  change 0 ≤ if x ≤ u z then tauWeight z else 0
  split
  · unfold tauWeight; positivity
  · exact le_rfl

theorem closedTail_anti {p : ℝ} (hp : 1 < p) {g : ℂ → ℝ} (cg : Continuous g) :
    AntitoneOn (closedTail (fun z => diskV p z * g z)) (Set.Ioi 0) := by
  have cm : Measurable (fun z => diskV p z * g z) := by
    unfold diskV
    exact Measurable.mul (by fun_prop) cg.measurable
  have hi {t : ℝ} (ht : 0 < t) :
      Integrable (fun z => if t ≤ diskV p z * g z then tauWeight z else 0) diskArea :=
    positive_level_integrable (weighted_integrable hp cg) ht
      (measurableSet_le measurable_const cm) (fun _ hz => hz)
  intro x hx y hy hxy
  apply integral_mono (hi hy) (hi hx)
  intro z
  change (if y ≤ diskV p z * g z then tauWeight z else 0) ≤
    if x ≤ diskV p z * g z then tauWeight z else 0
  by_cases h : y ≤ diskV p z * g z
  · rw [if_pos h, if_pos (hxy.trans h)]
  rw [if_neg h]
  split
  · unfold tauWeight; positivity
  · exact le_rfl

theorem closedTail_pos {p : ℝ} (hp : 1 < p) {g : ℂ → ℝ} (cg : Continuous g)
    {x : ℝ} (hx : 0 < x) {z : ℂ} (hz : ‖z‖ < 1) (hw : x < diskV p z * g z) :
    0 < closedTail (fun w => diskV p w * g w) x := by
  let u := fun w => diskV p w * g w
  have cu : Continuous u :=
    ((show Continuous (fun w : ℂ => 1-‖w‖^2) by fun_prop).rpow_const
      (fun _ => Or.inr (zero_le_one.trans hp.le))).mul cg
  let f := fun w => if x ≤ u w then tauWeight w else 0
  have hi : Integrable f diskArea :=
    positive_level_integrable (weighted_integrable hp cg) hx
      (measurableSet_le measurable_const cu.measurable) (fun _ h => h)
  have hf : 0 ≤ f := by
    intro w
    change 0 ≤ if x ≤ u w then tauWeight w else 0
    split
    · unfold tauWeight; positivity
    · exact le_rfl
  let U := Metric.ball (0 : ℂ) 1 ∩ {w | x < u w}
  have ho : IsOpen U := Metric.isOpen_ball.inter (isOpen_lt continuous_const cu)
  have hn : U.Nonempty := ⟨z, by rwa [Metric.mem_ball, dist_zero_right], hw⟩
  have hu : 0 < diskArea U := by
    rw [diskArea_open, Measure.restrict_apply ho.measurableSet,
      Set.inter_eq_self_of_subset_left (show U ⊆ Metric.ball (0:ℂ) 1 from Set.inter_subset_left)]
    exact ho.measure_pos volume hn
  apply (integral_pos_iff_support_of_nonneg hf hi).mpr
  refine hu.trans_le (measure_mono ?_)
  intro w h
  have hb : ‖w‖ < 1 := by simpa only [Metric.mem_ball, dist_zero_right] using h.1
  have hs : 0 < 1-‖w‖^2 := by nlinarith [norm_nonneg w]
  change f w ≠ 0
  unfold f
  rw [if_pos (show x ≤ u w from le_of_lt h.2)]
  exact (show 0 < tauWeight w by unfold tauWeight; positivity).ne'

#print axioms closedTail_nonneg
#print axioms closedTail_anti
#print axioms closedTail_pos
end Helson
