import StripBand
noncomputable section
namespace Helson
open Real Set MeasureTheory

theorem strip_weight {c d l u : ℝ} (hc : 0 < c) :
    IntegrableOn (fun z : ℝ × ℝ => 1/z.1^2) (stripBox c d l u) (volume.prod volume) := by
  have ci : ContinuousOn (fun z : ℝ × ℝ => 1/z.1^2) (stripBox c d l u) :=
    continuousOn_const.div (continuous_fst.pow 2).continuousOn
      (fun z hz => pow_ne_zero 2 (hc.trans_le hz.1.1).ne')
  exact ci.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)

theorem strip_band_tail {φ : ℝ → ℝ} {f : ℝ → ℝ → ℝ} {c b d l u s t : ℝ}
    (hc : 0 < c) (hcb : c ≤ b) (hd : b ≤ d) (hl : l ≤ u)
    (cp : Continuous φ) (cf : Continuous f.uncurry)
    (hu : ∀ x, φ x ≤ 1) (hz : ∀ x, x ≤ s → φ x = 0)
    (ht : ∀ z ∈ stripBox c d l u, b < z.1 → f z.1 z.2 < t) :
    stripArea l u b d (fun y x => φ (f y x)) ≤
      ∫ z in stripBox c d l u ∩ stripBand f s t, 1/z.1^2 ∂(volume.prod volume) := by
  let S := Ioc b d ×ˢ Icc l u
  let F := fun z : ℝ × ℝ => φ (f z.1 z.2)/z.1^2
  have hS : MeasurableSet S := measurableSet_Ioc.prod measurableSet_Icc
  have hB : MeasurableSet (stripBand f s t) := cf.measurable measurableSet_Ioo
  have hs : S ⊆ stripBox c d l u := fun z hz =>
    ⟨⟨hcb.trans hz.1.1.le,hz.1.2⟩,hz.2⟩
  have ci : ContinuousOn F (stripBox c d l u) :=
    (cp.comp cf).continuousOn.div (continuous_fst.pow 2).continuousOn
      (fun z hz => pow_ne_zero 2 (hc.trans_le hz.1.1).ne')
  have hi : IntegrableOn F S (volume.prod volume) :=
    (ci.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set hs
  have he : stripArea l u b d (fun y x => φ (f y x)) =
      ∫ z in S, F z ∂(volume.prod volume) := by
    unfold stripArea S
    rw [setIntegral_prod _ hi,intervalIntegral.integral_of_le hd]
    apply setIntegral_congr_fun measurableSet_Ioc
    intro y _
    simp only [F,integral_Icc_eq_integral_Ioc,intervalIntegral.integral_of_le hl,integral_div]
  rw [he,← setIntegral_indicator hB]
  have iw := (strip_weight (d := d) (l := l) (u := u) hc).indicator hB
  apply le_trans _ (setIntegral_mono_set iw (Filter.Eventually.of_forall fun z =>
    indicator_nonneg (fun _ _ => div_nonneg zero_le_one (sq_nonneg _)) z)
    (Filter.Eventually.of_forall hs))
  apply setIntegral_mono_on hi (iw.mono_set hs) hS
  intro z hzS
  by_cases h : z ∈ stripBand f s t
  · rw [indicator_of_mem h]
    exact div_le_div_of_nonneg_right (hu _) (sq_nonneg _)
  have hx : f z.1 z.2 ≤ s := le_of_not_gt (fun e => h ⟨e,ht z (hs hzS) hzS.1.1⟩)
  rw [indicator_of_not_mem h]
  unfold F
  rw [hz _ hx,zero_div]

#print axioms strip_weight
#print axioms strip_band_tail
end Helson
