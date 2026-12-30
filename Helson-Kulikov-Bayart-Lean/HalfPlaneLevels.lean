import StripSlopeLimit
import StripDegenerate
noncomputable section
namespace Helson
open Real Set MeasureTheory

def halfLevel (R : Set (ℝ × ℝ)) (f : ℝ → ℝ → ℝ) (t : ℝ) :=
  R ∩ f.uncurry ⁻¹' Ici t

theorem half_plane_levels {c d l u : ℝ} (hc : 0 < c)
    {f g v : ℝ → ℝ → ℝ}
    (cf : Continuous f.uncurry) (cg : Continuous g.uncurry) (cv : Continuous v.uncurry)
    (dx : ∀ y x, HasDerivAt (f y) (g y x) x)
    (dy : ∀ y x, HasDerivAt (fun j => f j x) (v y x) y)
    (ends : ∀ y ∈ Ioo c d, f y l ≤ 0 ∧ f y u ≤ 0)
    (base : ∀ x, f c x ≤ 0) (top : ∀ x, f d x ≤ 0) :
    ∀ᵐ t : ℝ, 0 < t → IsPreconnected (halfLevel (stripBox c d l u) f t) →
      2*√π*isoTarget (halfMass (halfLevel (stripBox c d l u) f t)) ≤
        deriv (stripVariation (stripBox c d l u) f g v) t := by
  have hm := strip_monotone (d := d) (l := l) (u := u) hc cf cg cv
  filter_upwards [hm.ae_differentiableAt] with t ht
  intro ht₀ hconn
  let K := halfLevel (stripBox c d l u) f t
  have hk : IsCompact K := (isCompact_Icc.prod isCompact_Icc).inter_right
    (isClosed_Ici.preimage cf)
  have hd := ht.hasDerivAt
  have hn := strip_nonnegative hm hd
  by_cases hz : halfMass K = 0
  · change 2*√π*isoTarget (halfMass K) ≤ _
    rw [hz]
    simpa [isoTarget] using hn
  have ne : K.Nonempty := by
    by_contra he
    exact hz (strip_flat (a := 0) fun z h => (he ⟨z,h⟩).elim)
  obtain ⟨⟨a,p⟩,ha,hmin⟩ := hk.exists_isMinOn ne continuous_fst.continuousOn
  obtain ⟨⟨b,q⟩,hb,hmax⟩ := hk.exists_isMaxOn ne continuous_fst.continuousOn
  have hab : a < b := by
    by_contra! h
    exact hz (strip_flat (a := a) fun z he => le_antisymm ((hmax he).trans h) (hmin he))
  have hca : c ≤ a := ha.1.1.1
  have hbd : b ≤ d := hb.1.1.2
  have hs : K ⊆ stripBox a b l u := fun z he => ⟨⟨hmin he,hmax he⟩,he.1.2⟩
  exact strip_slope_limit hk hconn hc hca hab hbd hs ha hb cf cg cv dx dy ht₀
    (fun y hy => ends y ⟨hca.trans_lt hy.1,hy.2.trans_le hbd⟩) base top
    (fun _ he => he.2) (fun z he h => lt_of_not_ge fun h' => (not_le.mpr h)
      (hmax (show z ∈ K from ⟨he,h'⟩))) hd

#print axioms half_plane_levels
end Helson
