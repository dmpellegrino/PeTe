import StripVariation
noncomputable section
namespace Helson
open Real Set MeasureTheory Filter Topology

theorem strip_monotone {c d l u : ℝ} (hc : 0 < c)
    {f g v : ℝ → ℝ → ℝ} (cf : Continuous f.uncurry)
    (cg : Continuous g.uncurry) (cv : Continuous v.uncurry) :
    Monotone (stripVariation (stripBox c d l u) f g v) := by
  intro s t hst
  apply sub_nonneg.mp
  apply le_trans _ (strip_increment hc hst cf cg cv)
  apply setIntegral_nonneg (show MeasurableSet (stripBox c d l u ∩ stripBand f s t) from
    (measurableSet_Icc.prod measurableSet_Icc).inter (cf.measurable measurableSet_Ioo))
  intro z hz
  exact div_nonneg (Real.sqrt_nonneg _) (hc.trans_le hz.1.1.1).le

theorem strip_flat {K : Set (ℝ × ℝ)} {a : ℝ} (h : ∀ z ∈ K, z.1 = a) :
    halfMass K = 0 := by
  have hs : K ⊆ ({a} : Set ℝ) ×ˢ (univ : Set ℝ) := fun z hz => ⟨h z hz,mem_univ _⟩
  have he : (volume.prod volume) K = 0 :=
    measure_mono_null hs (by rw [Measure.prod_prod,measure_singleton,zero_mul])
  unfold halfMass
  rw [Measure.restrict_eq_zero.mpr he,integral_zero_measure,zero_div]

theorem strip_nonnegative {V : ℝ → ℝ} (hm : Monotone V) {t D : ℝ}
    (hd : HasDerivAt V D t) : 0 ≤ D := by
  apply ge_of_tendsto ((hasDerivAt_iff_tendsto_slope.mp hd).mono_left (nhdsGT_le_nhdsNE t))
  filter_upwards [self_mem_nhdsWithin] with s hs
  rw [slope_def_field]
  exact div_nonneg (sub_nonneg.mpr (hm (le_of_lt hs))) (sub_nonneg.mpr (le_of_lt hs))

#print axioms strip_monotone
#print axioms strip_flat
#print axioms strip_nonnegative
end Helson
