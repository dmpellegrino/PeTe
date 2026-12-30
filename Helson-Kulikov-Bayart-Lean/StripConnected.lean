import StripArea
noncomputable section
namespace Helson
open Real Set MeasureTheory

theorem strip_connected {K : Set (ℝ × ℝ)} (hk : IsCompact K) (hc : IsPreconnected K)
    {c a b d l u p q : ℝ} (hc₀ : 0 < c) (hca : c ≤ a) (hab : a < b) (hbd : b ≤ d)
    (hs : K ⊆ Icc a b ×ˢ Icc l u) (ha : (a,p) ∈ K) (hb : (b,q) ∈ K)
    {f g v : ℝ → ℝ → ℝ}
    (cf : Continuous f.uncurry) (cg : Continuous g.uncurry) (cv : Continuous v.uncurry)
    (dx : ∀ y x, HasDerivAt (f y) (g y x) x)
    (dy : ∀ y x, HasDerivAt (fun s => f s x) (v y x) y)
    (ends : ∀ y ∈ Ioo a b, f y l = 0 ∧ f y u = 0)
    (base : ∀ x, f c x = 0) (top : ∀ x, f d x = 0)
    (h₀ : ∀ y x, 0 ≤ f y x) (h₁ : ∀ y x, f y x ≤ 1)
    (hf : ∀ z ∈ K, 1 ≤ f z.1 z.2) :
    2*√π*isoTarget (halfMass K) ≤ stripEnergy l u c d g v + (d-b)*((u-l)/b^2) := by
  have hpos := hc₀.trans_le hca
  have hl := (hs ha).2.1.trans (hs ha).2.2
  have hit := strip_hit hc ha hb (fun _ hz => (hs hz).2) hf
  have hm := strip_cover hk hpos hab.le hl hs cf h₀ hf
  have h := strip_smooth hc₀ hca hab hbd cf cg cv dx dy ends base top hit
    ((halfMass_nonneg K).trans hm) (by field_simp)
  have hh := mul_le_mul_of_nonneg_left (isoTarget_mono (halfMass_nonneg K) hm)
    (show 0 ≤ 2*√π by positivity)
  linarith only [hh,h,strip_positive hl hca h₀,strip_tail hl (hpos.trans hab) hbd cf h₁]

#print axioms strip_connected
end Helson
