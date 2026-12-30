import HalfPlaneLevels
noncomputable section
namespace Helson
open Real Set MeasureTheory Filter Topology intervalIntegral

theorem strip_smooth_local {c a b d l u A : ℝ}
    (hc : 0 < c) (hca : c ≤ a) (hab : a < b) (hbd : b ≤ d)
    {f g v : ℝ → ℝ → ℝ}
    (cf : Continuous f.uncurry) (cg : Continuous g.uncurry) (cv : Continuous v.uncurry)
    (dx : ∀ y x, HasDerivAt (f y) (g y x) x)
    (dy : ∀ y x, HasDerivAt (fun s => f s x) (v y x) y)
    (ends : ∀ y ∈ Ioo a b, f y l = 0 ∧ f y u = 0)
    (base : ∀ x ∈ Icc l u, f c x = 0) (top : ∀ x ∈ Icc l u, f d x = 0)
    (hit : ∀ y ∈ Ioo a b, ∃ t ∈ Icc l u, 1 ≤ f y t)
    (hA : 0 ≤ A) (hm : stripArea l u a b f = 4*π*A) :
    2*√π*isoTarget A + stripArea l u c a f ≤ stripEnergy l u c d g v + stripArea l u b d f := by
  have ha := hc.trans_le hca
  obtain ⟨t,ht,_⟩ := hit _ (Set.nonempty_Ioo.mpr hab).choose_spec
  have hlu := ht.1.trans ht.2
  have cm := continuous_parametric_intervalIntegral_of_continuous' (μ := volume) cf l u
  have cw := continuous_parametric_intervalIntegral_of_continuous' (μ := volume) cv l u
  have cp := continuous_parametric_intervalIntegral_of_continuous' (μ := volume)
    (f := fun y x => √(g y x^2+v y x^2)) ((cg.pow 2).add (cv.pow 2)).sqrt l u
  have dm := strip_differentiate cf cv dy l u
  apply strip_exterior hc hca hab.le hbd cm cw cp dm
    (fun y => strip_vertical (strip_section cg y) (strip_section cv y) hlu)
  · rw [intervalIntegral.integral_of_le hlu]
    exact setIntegral_eq_zero_of_forall_eq_zero (fun x hx => base x ⟨hx.1.le,hx.2⟩)
  · rw [intervalIntegral.integral_of_le hlu]
    exact setIntegral_eq_zero_of_forall_eq_zero (fun x hx => top x ⟨hx.1.le,hx.2⟩)
  exact strip_rectangle ha hab f g v (fun y _ => strip_section cg y)
    (fun y _ => strip_section cv y) (fun y _ => dx y) ends hit cm.continuousOn cw.continuousOn
    (fun y _ => dm y) (strip_integrable cp ha hab.le) hA hm

theorem strip_inner {K : Set (ℝ × ℝ)} (hk : IsCompact K)
    {c a b d l u p s t T : ℝ} (hc : 0 < c) (hca : c ≤ a) (hab : a < b) (hbd : b ≤ d)
    (hs : K ⊆ stripBox a b l u) (ha : (a,p) ∈ K)
    {f g v : ℝ → ℝ → ℝ}
    (cf : Continuous f.uncurry) (cg : Continuous g.uncurry) (cv : Continuous v.uncurry)
    (dx : ∀ y x, HasDerivAt (f y) (g y x) x)
    (dy : ∀ y x, HasDerivAt (fun j => f j x) (v y x) y)
    (hst : s < t)
    (hit : ∀ y ∈ Ioo a b, ∃ x ∈ Icc l u, t ≤ f y x) (ends : ∀ y ∈ Ioo a b, f y l ≤ s ∧ f y u ≤ s)
    (base : ∀ x ∈ Icc l u, f c x ≤ s) (top : ∀ x ∈ Icc l u, f d x ≤ s)
    (hf : ∀ z ∈ K, t ≤ f z.1 z.2)
    (ht : ∀ z ∈ stripBox c d l u, b < z.1 → f z.1 z.2 < T) :
    2*√π*isoTarget (halfMass K) ≤
      (∫ z in stripBox c d l u ∩ stripBand f s t, stripDensity g v z ∂(volume.prod volume))/(t-s) +
      ∫ z in stripBox c d l u ∩ stripBand f s T, 1/z.1^2 ∂(volume.prod volume) := by
  have hl := (hs ha).2.1.trans (hs ha).2.2
  have hcb := hca.trans hab.le
  have hpos := hc.trans_le hca
  have hd := sub_pos.mpr hst
  let E := ∫ z in stripBox c d l u ∩ stripBand f s t, stripDensity g v z ∂(volume.prod volume)
  let W := ∫ z in stripBox c d l u ∩ stripBand f s T, 1/z.1^2 ∂(volume.prod volume)
  have lim : Tendsto (fun r : ℝ => E/r+W) (𝓝[<] (t-s)) (𝓝 (E/(t-s)+W)) :=
    (((continuousAt_const.div continuousAt_id hd.ne').add continuousAt_const :
      ContinuousAt (fun r : ℝ => E/r+W) (t-s)).tendsto).mono_left nhdsWithin_le_nhds
  apply ge_of_tendsto lim
  filter_upwards [Ioo_mem_nhdsLT hd] with r hr
  obtain ⟨φ,cp,hn,hu,hlo,hhi,dn,du,dz⟩ := strip_ramp hst hr.1 hr.2
  let F := fun y x => φ (f y x)
  have cF : Continuous F.uncurry := cp.continuous.comp cf
  have hits : ∀ y ∈ Ioo a b, ∃ x ∈ Icc l u, 1 ≤ F y x := by
    intro y hy
    obtain ⟨x,hx,h⟩ := hit y hy
    exact ⟨x,hx,(hhi _ h).ge⟩
  have mass := strip_cover hk hpos hab.le hl hs cF (fun _ _ => hn _)
    (fun z hz => (hhi _ (hf z hz)).ge)
  have dp (x) := (cp.differentiable le_rfl x).hasDerivAt
  have H := strip_smooth_local hc hca hab hbd cF (strip_chain cp cf cg) (strip_chain cp cf cv)
    (fun y x => (dp _).comp x (dx y x)) (fun y x => (dp _).comp y (dy y x))
    (fun y hy => ⟨hlo _ (ends y hy).1,hlo _ (ends y hy).2⟩)
    (fun x hx => hlo _ (base x hx)) (fun x hx => hlo _ (top x hx)) hits
    ((halfMass_nonneg K).trans mass) (by field_simp)
  have hm := mul_le_mul_of_nonneg_left (isoTarget_mono (halfMass_nonneg K) mass)
    (show 0 ≤ 2*√π by positivity)
  exact hm.trans ((le_add_of_nonneg_right (strip_positive hl hca (f := F) (fun _ _ => hn _))).trans
    (H.trans (add_le_add (strip_band_energy hc (hcb.trans hbd) hl cp cf cg cv dn du dz)
      (strip_band_tail hc hcb hbd hl cp.continuous cf hu hlo ht))))

#print axioms strip_inner
end Helson
