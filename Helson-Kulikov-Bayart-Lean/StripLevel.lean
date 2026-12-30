import StripBandTail
noncomputable section
namespace Helson
open Real Set MeasureTheory Filter Topology

theorem strip_level {K : Set (ℝ × ℝ)} (hk : IsCompact K) (hconn : IsPreconnected K)
    {c a b d l u p q s t : ℝ} (hc : 0 < c) (hca : c ≤ a) (hab : a < b) (hbd : b ≤ d)
    (hs : K ⊆ stripBox a b l u) (ha : (a,p) ∈ K) (hb : (b,q) ∈ K)
    {f g v : ℝ → ℝ → ℝ}
    (cf : Continuous f.uncurry) (cg : Continuous g.uncurry) (cv : Continuous v.uncurry)
    (dx : ∀ y x, HasDerivAt (f y) (g y x) x)
    (dy : ∀ y x, HasDerivAt (fun j => f j x) (v y x) y)
    (hst : s < t) (ends : ∀ y ∈ Ioo a b, f y l ≤ s ∧ f y u ≤ s)
    (base : ∀ x, f c x ≤ s) (top : ∀ x, f d x ≤ s)
    (hf : ∀ z ∈ K, t ≤ f z.1 z.2)
    (ht : ∀ z ∈ stripBox c d l u, b < z.1 → f z.1 z.2 < t) :
    2*√π*isoTarget (halfMass K) ≤
      (∫ z in stripBox c d l u ∩ stripBand f s t, stripDensity g v z ∂(volume.prod volume))/(t-s) +
      ∫ z in stripBox c d l u ∩ stripBand f s t, 1/z.1^2 ∂(volume.prod volume) := by
  have hl := (hs ha).2.1.trans (hs ha).2.2
  have hcb := hca.trans hab.le
  have hpos := hc.trans_le hca
  have hd := sub_pos.mpr hst
  let E := ∫ z in stripBox c d l u ∩ stripBand f s t, stripDensity g v z ∂(volume.prod volume)
  let W := ∫ z in stripBox c d l u ∩ stripBand f s t, 1/z.1^2 ∂(volume.prod volume)
  have lim : Tendsto (fun r : ℝ => E/r+W) (𝓝[<] (t-s)) (𝓝 (E/(t-s)+W)) :=
    (((continuousAt_const.div continuousAt_id hd.ne').add continuousAt_const :
      ContinuousAt (fun r : ℝ => E/r+W) (t-s)).tendsto).mono_left nhdsWithin_le_nhds
  apply ge_of_tendsto lim
  filter_upwards [Ioo_mem_nhdsLT hd] with r hr
  obtain ⟨φ,cp,hn,hu,hlo,hhi,dn,du,dz⟩ := strip_ramp hst hr.1 hr.2
  let F := fun y x => φ (f y x)
  have cF : Continuous F.uncurry := cp.continuous.comp cf
  have hit := strip_hit hconn ha hb (fun _ hz => (hs hz).2)
    (f := F) (fun z hz => (hhi _ (hf z hz)).ge)
  have mass := strip_cover hk hpos hab.le hl hs cF (fun _ _ => hn _)
    (fun z hz => (hhi _ (hf z hz)).ge)
  have dp (x) := (cp.differentiable le_rfl x).hasDerivAt
  have H := strip_smooth hc hca hab hbd cF (strip_chain cp cf cg) (strip_chain cp cf cv)
    (fun y x => (dp _).comp x (dx y x)) (fun y x => (dp _).comp y (dy y x))
    (fun y hy => ⟨hlo _ (ends y hy).1,hlo _ (ends y hy).2⟩)
    (fun x => hlo _ (base x)) (fun x => hlo _ (top x)) hit
    ((halfMass_nonneg K).trans mass) (by field_simp)
  have hm := mul_le_mul_of_nonneg_left (isoTarget_mono (halfMass_nonneg K) mass)
    (show 0 ≤ 2*√π by positivity)
  exact hm.trans ((le_add_of_nonneg_right (strip_positive hl hca (f := F) (fun _ _ => hn _))).trans
    (H.trans (add_le_add (strip_band_energy hc (hcb.trans hbd) hl cp cf cg cv dn du dz)
      (strip_band_tail hc hcb hbd hl cp.continuous cf hu hlo ht))))

#print axioms strip_level
end Helson
