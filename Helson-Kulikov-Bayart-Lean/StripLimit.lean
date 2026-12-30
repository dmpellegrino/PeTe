import StripConnected
noncomputable section
namespace Helson
open Real Set MeasureTheory Filter Topology

theorem strip_limit {K : Set (ℝ × ℝ)} (hk : IsCompact K) (hc : IsPreconnected K)
    {c a b l u p q : ℝ} (hc₀ : 0 < c) (hca : c ≤ a) (hab : a < b)
    (hs : K ⊆ Icc a b ×ˢ Icc l u) (ha : (a,p) ∈ K) (hb : (b,q) ∈ K)
    {ι : Type*} {L : Filter ι} [L.NeBot] {d : ι → ℝ} (hd : Tendsto d L (𝓝 b))
    {f g v : ι → ℝ → ℝ → ℝ}
    (approx : ∀ᶠ i in L, b ≤ d i ∧ Continuous (f i).uncurry ∧
      Continuous (g i).uncurry ∧ Continuous (v i).uncurry ∧
      (∀ y x, HasDerivAt (f i y) (g i y x) x) ∧
      (∀ y x, HasDerivAt (fun s => f i s x) (v i y x) y) ∧
      (∀ y ∈ Ioo a b, f i y l = 0 ∧ f i y u = 0) ∧
      (∀ x, f i c x = 0) ∧ (∀ x, f i (d i) x = 0) ∧
      (∀ y x, 0 ≤ f i y x) ∧ (∀ y x, f i y x ≤ 1) ∧
      (∀ z ∈ K, 1 ≤ f i z.1 z.2)) :
    ∀ t < 2*√π*isoTarget (halfMass K), ∀ᶠ i in L, t < stripEnergy l u c (d i) (g i) (v i) := by
  intro t ht
  have he : Tendsto (fun i => (d i-b)*((u-l)/b^2)) L (𝓝 0) := by
    simpa using (hd.sub_const b).mul_const ((u-l)/b^2)
  filter_upwards [approx,he.eventually (gt_mem_nhds (sub_pos.mpr ht))] with i hi hi'
  obtain ⟨hbd,cf,cg,cv,dx,dy,ends,base,top,h₀,h₁,hf⟩ := hi
  have h := strip_connected hk hc hc₀ hca hab hbd hs ha hb cf cg cv dx dy ends base top h₀ h₁ hf
  change (d i-b)*((u-l)/b^2) < 2*√π*isoTarget (halfMass K)-t at hi'
  linarith only [h,hi']

#print axioms strip_limit
end Helson
