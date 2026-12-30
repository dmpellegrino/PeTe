import StripLevel
noncomputable section
namespace Helson
open Real Set MeasureTheory Filter Topology

def stripVariation (R : Set (ℝ × ℝ)) (f g v : ℝ → ℝ → ℝ) (t : ℝ) :=
  ∫ z in R, (f.uncurry ⁻¹' Iic t).indicator (stripDensity g v) z ∂(volume.prod volume)

theorem strip_increment {c d l u s t : ℝ} (hc : 0 < c) (hst : s ≤ t)
    {f g v : ℝ → ℝ → ℝ} (cf : Continuous f.uncurry)
    (cg : Continuous g.uncurry) (cv : Continuous v.uncurry) :
    (∫ z in stripBox c d l u ∩ stripBand f s t, stripDensity g v z ∂(volume.prod volume)) ≤
    stripVariation (stripBox c d l u) f g v t - stripVariation (stripBox c d l u) f g v s := by
  have hi := strip_density (d := d) (l := l) (u := u) cg cv hc
  have hB : MeasurableSet (stripBand f s t) := cf.measurable measurableSet_Ioo
  have hR : MeasurableSet (stripBox c d l u) := measurableSet_Icc.prod measurableSet_Icc
  unfold stripVariation
  have h (x : ℝ) := hi.indicator (cf.measurable (measurableSet_Iic (a := x)))
  rw [← setIntegral_indicator hB, ← integral_sub (h t) (h s)]
  apply setIntegral_mono_on (hi.indicator hB) ((h t).sub (h s)) hR
  intro z hz
  have hp : 0 ≤ stripDensity g v z := div_nonneg (Real.sqrt_nonneg _) (hc.trans_le hz.1.1).le
  by_cases he : f.uncurry z ≤ s
  · simp [stripBand,he,he.trans hst,not_lt.mpr he]
  by_cases ht : f.uncurry z ≤ t
  · by_cases hmem : z ∈ stripBand f s t <;> simp [hmem,ht,he,hp]
  simp [stripBand,he,ht,not_lt.mpr (not_le.mp ht).le]

theorem strip_vanish {c d l u t : ℝ} (hc : 0 < c) {f : ℝ → ℝ → ℝ}
    (cf : Continuous f.uncurry) :
    Tendsto (fun s => ∫ z in stripBox c d l u ∩ stripBand f s t,
      1/z.1^2 ∂(volume.prod volume)) (𝓝[<] t) (𝓝 0) := by
  let W := fun z : ℝ × ℝ => 1/z.1^2
  have hi := strip_weight (d := d) (l := l) (u := u) hc
  have hB (s : ℝ) : MeasurableSet (stripBand f s t) := cf.measurable measurableSet_Ioo
  simp_rw [← setIntegral_indicator (hB _)]
  have lim := tendsto_integral_filter_of_dominated_convergence
    (μ := (volume.prod volume).restrict (stripBox c d l u))
    (l := 𝓝[<] t) (F := fun s => (stripBand f s t).indicator W)
    (f := fun _ => (0:ℝ)) (fun z => ‖W z‖)
    (Eventually.of_forall fun s => (hi.indicator (hB s)).aestronglyMeasurable)
    (Eventually.of_forall fun s => Eventually.of_forall fun z => by
      by_cases h : z ∈ stripBand f s t <;> simp [h]) hi.norm (by
      filter_upwards with z
      apply tendsto_const_nhds.congr'
      by_cases h : f.uncurry z < t
      · filter_upwards [Ioo_mem_nhdsLT h] with s hs
        exact (indicator_of_not_mem (fun he : z ∈ stripBand f s t =>
          (not_lt.mpr hs.1.le) he.1) W).symm
      exact Eventually.of_forall fun s =>
        (indicator_of_not_mem (fun he : z ∈ stripBand f s t => h he.2) W).symm)
  simpa only [integral_zero] using lim

#print axioms strip_increment
#print axioms strip_vanish
end Helson
