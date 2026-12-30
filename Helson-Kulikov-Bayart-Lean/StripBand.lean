import StripProduct
import StripRamp
noncomputable section
namespace Helson
open Real Set MeasureTheory

def stripBand (f : ℝ → ℝ → ℝ) (s t : ℝ) := f.uncurry ⁻¹' Ioo s t

def stripChain (φ : ℝ → ℝ) (f g : ℝ → ℝ → ℝ) :=
  fun y x => deriv φ (f y x) * g y x

theorem strip_chain {φ : ℝ → ℝ} {f g : ℝ → ℝ → ℝ} (cp : ContDiff ℝ 1 φ)
    (cf : Continuous f.uncurry) (cg : Continuous g.uncurry) :
    Continuous (stripChain φ f g).uncurry :=
  ((cp.continuous_deriv le_rfl).comp cf).mul cg

theorem strip_band_energy {φ : ℝ → ℝ} {f g v : ℝ → ℝ → ℝ} {c d l u s t r : ℝ}
    (hc : 0 < c) (hd : c ≤ d) (hl : l ≤ u) (cp : ContDiff ℝ 1 φ)
    (cf : Continuous f.uncurry) (cg : Continuous g.uncurry) (cv : Continuous v.uncurry)
    (hn : ∀ x, 0 ≤ deriv φ x) (hu : ∀ x, deriv φ x ≤ 1/r)
    (hz : ∀ x, x ∉ Ioo s t → deriv φ x = 0) :
    stripEnergy l u c d (stripChain φ f g) (stripChain φ f v) ≤
    (∫ z in stripBox c d l u ∩ stripBand f s t, stripDensity g v z ∂(volume.prod volume))/r := by
  have hB : MeasurableSet (stripBand f s t) := cf.measurable measurableSet_Ioo
  have hR : MeasurableSet (stripBox c d l u) := measurableSet_Icc.prod measurableSet_Icc
  have h₁ := strip_chain cp cf cg
  have h₂ := strip_chain cp cf cv
  rw [strip_energy_eq h₁ h₂ hc hd hl,← setIntegral_indicator hB,← integral_div]
  apply setIntegral_mono_on (strip_density h₁ h₂ hc)
    (((strip_density cg cv hc).indicator hB).div_const r) hR
  intro z hzR
  have hy := hc.trans_le hzR.1.1
  have he : stripDensity (stripChain φ f g) (stripChain φ f v) z =
      deriv φ (f z.1 z.2) * stripDensity g v z := by
    unfold stripDensity stripChain
    rw [mul_pow,mul_pow,← mul_add,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (hn _),mul_div_assoc]
  rw [he]
  by_cases h : z ∈ stripBand f s t
  · rw [indicator_of_mem h]
    have hp : 0 ≤ stripDensity g v z := div_nonneg (Real.sqrt_nonneg _) hy.le
    exact (mul_le_mul_of_nonneg_right (hu _) hp).trans_eq (by ring)
  rw [indicator_of_not_mem h,hz (f z.1 z.2) h,zero_mul,zero_div]

#print axioms strip_chain
#print axioms strip_band_energy
end Helson
