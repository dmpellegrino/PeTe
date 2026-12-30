import DiskCapacity

noncomputable section
namespace Helson
open MeasureTheory

theorem tau_on_support {g : ℂ → ℝ} (hs : tsupport g ⊆ Metric.ball (0:ℂ) 1) :
    ContinuousOn tauWeight (tsupport g) ∧ IsCompact (tsupport g) := by
  refine ⟨?_, (isCompact_closedBall (0:ℂ) 1).of_isClosed_subset (isClosed_tsupport g)
    (hs.trans Metric.ball_subset_closedBall)⟩
  unfold tauWeight
  apply ContinuousOn.div continuousOn_const (by fun_prop)
  intro z hz
  have h := hs hz
  rw [Metric.mem_ball, dist_zero_right] at h
  exact pow_ne_zero _ (show 0 < 1-‖z‖^2 by nlinarith [norm_nonneg z]).ne'

theorem compact_tails {g : ℂ → ℝ} (cg : Continuous g)
    (hs : tsupport g ⊆ Metric.ball (0:ℂ) 1) {r : ℝ} (hr : 0 < r) :
    Integrable (fun z => if 0 < g z then tauWeight z else 0) diskArea ∧
    Integrable (fun z => if r ≤ g z then tauWeight z else 0) diskArea := by
  obtain ⟨ct,hc⟩ := tau_on_support hs
  have hi : IntegrableOn tauWeight (tsupport g) volume := ct.integrableOn_compact hc
  have it : IntegrableOn tauWeight (tsupport g) diskArea :=
    hi.mono_measure Measure.restrict_le_self
  have h0 : {z | 0 < g z} ⊆ tsupport g :=
    fun _ hz => subset_tsupport g (ne_of_gt hz)
  have h1 : {z | r ≤ g z} ⊆ tsupport g :=
    fun _ hz => subset_tsupport g (ne_of_gt (hr.trans_le hz))
  exact ⟨(it.mono_set h0).integrable_indicator (measurableSet_lt measurable_const cg.measurable),
    (it.mono_set h1).integrable_indicator (measurableSet_le measurable_const cg.measurable)⟩

theorem compact_weighted {g : ℂ → ℝ} (cg : Continuous g)
    (hs : tsupport g ⊆ Metric.ball (0:ℂ) 1) (f : ℝ → ℝ) (cf : Continuous f) (hf : f 0 = 0) :
    Integrable (fun z => f (g z) * tauWeight z) diskArea := by
  obtain ⟨ct,hc⟩ := tau_on_support hs
  have hi : IntegrableOn (fun z => f (g z) * tauWeight z) (tsupport g) volume :=
    ((cf.comp cg).continuousOn.mul ct).integrableOn_compact hc
  apply (hi.integrable_indicator (isClosed_tsupport g).measurableSet).integrableOn.congr
  filter_upwards with z
  by_cases hz : z ∈ tsupport g
  · exact Set.indicator_of_mem hz _
  · have h : g z = 0 := by
      by_contra hn
      exact hz (subset_tsupport g hn)
    simp [hz,h,hf]

theorem sobolev_tails {g : ℂ → ℝ} (cg : ContDiff ℝ 1 g)
    (hs : tsupport g ⊆ Metric.ball (0:ℂ) 1) (hg : ∀ z, 0 ≤ g z) {r : ℝ} (hr : 0 < r) :
    r^2 * (closedTail g r * (1+closedTail g r)) ≤
      (∫ z, g z ^ 2 * tauWeight z ∂diskArea) + (∫ z, g z * tauWeight z ∂diskArea)^2 := by
  have hτ (z : ℂ) : 0 ≤ tauWeight z := by unfold tauWeight; positivity
  have h (f : ℝ → ℝ) (cf : Continuous f) (hf : f 0 = 0) (mf : MonotoneOn f (Set.Ici 0)) :
      f r * closedTail g r ≤ ∫ z, f (g z) * tauWeight z ∂diskArea := by
    unfold closedTail
    rw [← integral_const_mul]
    apply integral_mono (((compact_tails cg.continuous hs hr).2).const_mul (f r))
      (compact_weighted cg.continuous hs f cf hf)
    intro z
    change f r * (if r ≤ g z then tauWeight z else 0) ≤ f (g z) * tauWeight z
    split_ifs with hz
    · exact mul_le_mul_of_nonneg_right (mf hr.le (hg z) hz) (hτ z)
    · rw [mul_zero]
      exact mul_nonneg (hf.symm.le.trans (mf (show (0 : ℝ) ∈ Set.Ici 0 by simp) (hg z) (hg z))) (hτ z)
  have h1 := h id continuous_id rfl (fun _ _ _ _ hxy => hxy)
  have h2 := h (fun t => t^2) (by fun_prop) (by norm_num)
    (fun _ hx _ _ hxy => pow_le_pow_left₀ hx hxy _)
  have h0 := mul_nonneg hr.le (closedTail_nonneg g r)
  calc
    _ = r^2*closedTail g r + (r*closedTail g r)^2 := by ring
    _ ≤ _ := add_le_add h2 (pow_le_pow_left₀ h0 h1 2)

#print axioms tau_on_support
#print axioms compact_tails
#print axioms compact_weighted
#print axioms sobolev_tails
end Helson
