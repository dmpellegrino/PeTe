import StripInner
noncomputable section
namespace Helson
open Real Set MeasureTheory Filter Topology

theorem strip_split {c d m l u : ℝ} (h : c ≤ m) (k : m ≤ d)
    {S : Set (ℝ × ℝ)} (hs : MeasurableSet S) {F : ℝ × ℝ → ℝ}
    (hi : IntegrableOn F (stripBox c d l u) (volume.prod volume)) :
    (∫ z in stripBox c d l u ∩ S, F z ∂(volume.prod volume)) =
    (∫ z in stripBox c m l u ∩ S, F z ∂(volume.prod volume)) +
    (∫ z in stripBox m d l u ∩ S, F z ∂(volume.prod volume)) := by
  let A := (Ico c m ×ˢ Icc l u) ∩ S
  let B := stripBox m d l u ∩ S
  have ha : A ⊆ stripBox c d l u := fun _ hz =>
    ⟨⟨hz.1.1.1,hz.1.1.2.le.trans k⟩,hz.1.2⟩
  have hb : B ⊆ stripBox c d l u := fun _ hz =>
    ⟨⟨h.trans hz.1.1.1,hz.1.1.2⟩,hz.1.2⟩
  have he : stripBox c d l u ∩ S = A ∪ B := by
    ext z
    constructor
    · intro hz
      rcases lt_or_ge z.1 m with e|e
      · exact Or.inl ⟨⟨⟨hz.1.1.1,e⟩,hz.1.2⟩,hz.2⟩
      exact Or.inr ⟨⟨⟨e,hz.1.1.2⟩,hz.1.2⟩,hz.2⟩
    rintro (hz|hz)
    · exact ⟨ha hz,hz.2⟩
    exact ⟨hb hz,hz.2⟩
  have dis : Disjoint A B := disjoint_left.mpr fun _ a b => (not_lt.mpr b.1.1.1) a.1.1.2
  rw [he,setIntegral_union dis ((measurableSet_Icc.prod measurableSet_Icc).inter hs)
    (hi.mono_set ha) (hi.mono_set hb)]
  congr 1
  apply setIntegral_congr_set
  have hn : (volume.prod volume) (({m} : Set ℝ) ×ˢ (univ : Set ℝ)) = 0 := by
    rw [Measure.prod_prod,measure_singleton,zero_mul]
  filter_upwards [compl_mem_ae_iff.mpr hn] with z hz
  have ne : z.1 ≠ m := fun e => hz ⟨e,mem_univ _⟩
  exact propext ⟨fun a => ⟨⟨⟨a.1.1.1,a.1.1.2.le⟩,a.1.2⟩,a.2⟩,
    fun a => ⟨⟨⟨a.1.1.1,lt_of_le_of_ne a.1.1.2 ne⟩,a.1.2⟩,a.2⟩⟩

def stripCost (c d l u : ℝ) (f g v : ℝ → ℝ → ℝ) (s t T : ℝ) :=
  (∫ z in stripBox c d l u ∩ stripBand f s t, stripDensity g v z ∂(volume.prod volume))/(t-s) +
  ∫ z in stripBox c d l u ∩ stripBand f s T, 1/z.1^2 ∂(volume.prod volume)

theorem strip_cost_pos {c d l u s t T : ℝ} {f g v : ℝ → ℝ → ℝ}
    (hc : 0 < c) (cf : Continuous f.uncurry) (hs : s < t) :
    0 ≤ stripCost c d l u f g v s t T := by
  apply add_nonneg _ (integral_nonneg fun _ => div_nonneg zero_le_one (sq_nonneg _))
  apply div_nonneg _ (sub_pos.mpr hs).le
  apply setIntegral_nonneg ((measurableSet_Icc.prod measurableSet_Icc).inter
    (cf.measurable measurableSet_Ioo))
  exact fun _ hz => div_nonneg (Real.sqrt_nonneg _) (hc.trans_le hz.1.1.1).le

theorem strip_join {c d m l u s t T : ℝ} {f g v : ℝ → ℝ → ℝ}
    (hc : 0 < c) (h : c ≤ m) (k : m ≤ d)
    (cf : Continuous f.uncurry) (cg : Continuous g.uncurry) (cv : Continuous v.uncurry)
    (a : 2*√π*isoTarget (halfMass (halfLevel (stripBox c m l u) f T)) ≤
      stripCost c m l u f g v s t T)
    (b : 2*√π*isoTarget (halfMass (halfLevel (stripBox m d l u) f T)) ≤
      stripCost m d l u f g v s t T) :
    2*√π*isoTarget (halfMass (halfLevel (stripBox c d l u) f T)) ≤
      stripCost c d l u f g v s t T := by
  have e : halfMass (halfLevel (stripBox c d l u) f T) =
      halfMass (halfLevel (stripBox c m l u) f T) + halfMass (halfLevel (stripBox m d l u) f T) := by
    unfold halfMass halfLevel
    rw [strip_split h k (cf.measurable measurableSet_Ici) (strip_weight hc),add_div]
  rw [e]
  refine (mul_le_mul_of_nonneg_left (isoTarget_subadd (halfMass_nonneg _) (halfMass_nonneg _))
    (show 0 ≤ 2*√π by positivity)).trans ?_
  rw [mul_add]
  refine (add_le_add a b).trans_eq ?_
  unfold stripCost stripBand
  rw [strip_split h k (cf.measurable measurableSet_Ioo) (strip_density cg cv hc),
    strip_split h k (cf.measurable measurableSet_Ioo) (strip_weight hc),add_div]
  ring

#print axioms strip_join
end Helson
