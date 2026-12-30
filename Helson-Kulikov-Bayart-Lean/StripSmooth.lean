import StripExterior
noncomputable section
namespace Helson
open Real Set MeasureTheory intervalIntegral

def stripArea (l u a b : ℝ) (f : ℝ → ℝ → ℝ) :=
  ∫ y in a..b, (∫ x in l..u, f y x)/y^2

def stripEnergy (l u c d : ℝ) (g v : ℝ → ℝ → ℝ) :=
  ∫ y in c..d, (∫ x in l..u, √(g y x^2+v y x^2))/y

theorem strip_smooth {c a b d l u A : ℝ}
    (hc : 0 < c) (hca : c ≤ a) (hab : a < b) (hbd : b ≤ d)
    {f g v : ℝ → ℝ → ℝ}
    (cf : Continuous f.uncurry) (cg : Continuous g.uncurry) (cv : Continuous v.uncurry)
    (dx : ∀ y x, HasDerivAt (f y) (g y x) x)
    (dy : ∀ y x, HasDerivAt (fun s => f s x) (v y x) y)
    (ends : ∀ y ∈ Ioo a b, f y l = 0 ∧ f y u = 0)
    (base : ∀ x, f c x = 0) (top : ∀ x, f d x = 0)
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
  · simp [base]
  · simp [top]
  exact strip_rectangle ha hab f g v (fun y _ => strip_section cg y)
    (fun y _ => strip_section cv y) (fun y _ => dx y) ends hit cm.continuousOn cw.continuousOn
    (fun y _ => dm y) (strip_integrable cp ha hab.le) hA hm

#print axioms strip_smooth
end Helson
