import StripTail
noncomputable section
namespace Helson
open Real Set MeasureTheory

def halfMass (K : Set (ℝ × ℝ)) :=
  (∫ z in K, 1/z.1^2 ∂(volume.prod volume))/(4*π)

theorem halfMass_nonneg (K : Set (ℝ × ℝ)) : 0 ≤ halfMass K :=
  div_nonneg (integral_nonneg fun _ => div_nonneg zero_le_one (sq_nonneg _)) (by positivity)

theorem strip_cover {K : Set (ℝ × ℝ)} (hk : IsCompact K)
    {a b l u : ℝ} (ha : 0 < a) (hab : a ≤ b) (hl : l ≤ u)
    (hs : K ⊆ Icc a b ×ˢ Icc l u) {f : ℝ → ℝ → ℝ}
    (cf : Continuous f.uncurry) (hn : ∀ y x, 0 ≤ f y x)
    (hf : ∀ z ∈ K, 1 ≤ f z.1 z.2) :
    halfMass K ≤ stripArea l u a b f / (4*π) := by
  let F := fun z : ℝ × ℝ => f z.1 z.2/z.1^2
  let R := Icc a b ×ˢ Icc l u
  have hp (z : ℝ × ℝ) (hz : z ∈ R) := pow_ne_zero 2 (ha.trans_le hz.1.1).ne'
  have ci : ContinuousOn F R := cf.continuousOn.div (continuous_fst.pow 2).continuousOn hp
  have hi : IntegrableOn F R (volume.prod volume) :=
    ci.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  have hw : IntegrableOn (fun z : ℝ × ℝ => 1/z.1^2) K (volume.prod volume) :=
    (continuousOn_const.div (continuous_fst.pow 2).continuousOn (fun z hz => hp z (hs hz))).integrableOn_compact hk
  unfold halfMass
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply le_trans (setIntegral_mono_on hw (hi.mono_set hs) hk.measurableSet
    (fun z hz => div_le_div_of_nonneg_right (hf z hz) (sq_nonneg _)))
  apply le_trans (setIntegral_mono_set hi
    (Filter.Eventually.of_forall fun z => div_nonneg (hn z.1 z.2) (sq_nonneg _)) (Filter.Eventually.of_forall hs))
  apply le_of_eq
  unfold R stripArea
  rw [setIntegral_prod F hi, integral_Icc_eq_integral_Ioc,intervalIntegral.integral_of_le hab]
  apply setIntegral_congr_fun measurableSet_Ioc
  intro y _
  simp only [F,integral_Icc_eq_integral_Ioc,intervalIntegral.integral_of_le hl,integral_div]

#print axioms halfMass_nonneg
#print axioms strip_cover
end Helson
