import StripVariation
noncomputable section
namespace Helson
open Real Set MeasureTheory Filter Topology

theorem strip_slope_limit {K : Set (ℝ × ℝ)} (hk : IsCompact K) (hconn : IsPreconnected K)
    {c a b d l u p q t D : ℝ} (hc : 0 < c) (hca : c ≤ a) (hab : a < b) (hbd : b ≤ d)
    (hs : K ⊆ stripBox a b l u) (ha : (a,p) ∈ K) (hb : (b,q) ∈ K)
    {f g v : ℝ → ℝ → ℝ}
    (cf : Continuous f.uncurry) (cg : Continuous g.uncurry) (cv : Continuous v.uncurry)
    (dx : ∀ y x, HasDerivAt (f y) (g y x) x)
    (dy : ∀ y x, HasDerivAt (fun j => f j x) (v y x) y)
    (ht₀ : 0 < t) (ends : ∀ y ∈ Ioo a b, f y l ≤ 0 ∧ f y u ≤ 0)
    (base : ∀ x, f c x ≤ 0) (top : ∀ x, f d x ≤ 0)
    (hf : ∀ z ∈ K, t ≤ f z.1 z.2)
    (ht : ∀ z ∈ stripBox c d l u, b < z.1 → f z.1 z.2 < t)
    (hd : HasDerivAt (stripVariation (stripBox c d l u) f g v) D t) :
    2*√π*isoTarget (halfMass K) ≤ D := by
  have h := (hasDerivAt_iff_tendsto_slope.mp hd).mono_left (nhdsLT_le_nhdsNE t)
  have hw := strip_vanish (d := d) (l := l) (u := u) (t := t) hc cf
  have lim := h.add hw
  rw [add_zero] at lim
  apply ge_of_tendsto lim
  filter_upwards [Ioo_mem_nhdsLT ht₀] with s hs'
  have e := strip_level hk hconn hc hca hab hbd hs ha hb cf cg cv dx dy hs'.2
    (fun y hy => ⟨(ends y hy).1.trans hs'.1.le,(ends y hy).2.trans hs'.1.le⟩)
    (fun x => (base x).trans hs'.1.le) (fun x => (top x).trans hs'.1.le) hf ht
  rw [slope_def_field,← neg_div_neg_eq,neg_sub,neg_sub]
  exact e.trans (add_le_add (div_le_div_of_nonneg_right
    (strip_increment hc hs'.2.le cf cg cv) (sub_pos.mpr hs'.2).le) le_rfl)

#print axioms strip_slope_limit
end Helson
