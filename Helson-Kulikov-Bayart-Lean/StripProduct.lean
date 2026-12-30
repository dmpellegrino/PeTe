import StripLimit
noncomputable section
namespace Helson
open Real Set MeasureTheory

def stripBox (c d l u : ℝ) := Icc c d ×ˢ Icc l u

theorem strip_product {a b l u : ℝ} (ha : 0 < a) (hab : a ≤ b) (hl : l ≤ u)
    {F : ℝ × ℝ → ℝ} (cf : Continuous F) (n : ℕ) :
    (∫ y in a..b, (∫ x in l..u, F (y,x))/y^n) =
    ∫ z in stripBox a b l u, F z/z.1^n ∂(volume.prod volume) := by
  have ci : ContinuousOn (fun z => F z/z.1^n) (stripBox a b l u) :=
    cf.continuousOn.div (continuous_fst.pow n).continuousOn
      (fun z hz => pow_ne_zero n (ha.trans_le hz.1.1).ne')
  have hi := ci.integrableOn_compact (μ := volume.prod volume) (isCompact_Icc.prod isCompact_Icc)
  unfold stripBox
  rw [setIntegral_prod _ hi,integral_Icc_eq_integral_Ioc,intervalIntegral.integral_of_le hab]
  apply setIntegral_congr_fun measurableSet_Ioc
  intro y _
  simp only [integral_Icc_eq_integral_Ioc,intervalIntegral.integral_of_le hl,integral_div]

def stripDensity (g v : ℝ → ℝ → ℝ) (z : ℝ × ℝ) :=
  √(g z.1 z.2^2 + v z.1 z.2^2)/z.1

theorem strip_density {g v : ℝ → ℝ → ℝ} (cg : Continuous g.uncurry)
    (cv : Continuous v.uncurry) {c d l u : ℝ} (hc : 0 < c) :
    IntegrableOn (stripDensity g v) (stripBox c d l u) (volume.prod volume) := by
  have h : ContinuousOn (stripDensity g v) (stripBox c d l u) :=
    ((cg.pow 2).add (cv.pow 2)).sqrt.continuousOn.div continuous_fst.continuousOn
      (fun z hz => (hc.trans_le hz.1.1).ne')
  exact h.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)

theorem strip_energy_eq {g v : ℝ → ℝ → ℝ} (cg : Continuous g.uncurry)
    (cv : Continuous v.uncurry) {c d l u : ℝ} (hc : 0 < c) (hd : c ≤ d) (hl : l ≤ u) :
    stripEnergy l u c d g v =
      ∫ z in stripBox c d l u, stripDensity g v z ∂(volume.prod volume) := by
  simpa only [pow_one,stripEnergy,stripDensity] using
    strip_product hc hd hl ((cg.pow 2).add (cv.pow 2)).sqrt 1

#print axioms strip_product
#print axioms strip_density
#print axioms strip_energy_eq
end Helson
