import LevelSobolev
import VariationBand
import RampFamily
import RampDerivative
import LeftSlope

noncomputable section
namespace Helson
open MeasureTheory Filter Topology Set
open scoped Real

/-- Isoperimetry in the relaxed formulation of perimeter. Every C¹ approximation of
the indicator of a compact set has at least the perimeter of the disk of equal area
in the lower limit. Only approximants valued in [0,1] are needed. -/
def DiskIsoperimetry : Prop :=
  ∀ K : Set ℂ, IsCompact K → K ⊆ Metric.ball (0:ℂ) 1 →
    ∀ f : ℝ → ℂ → ℝ,
    (∀ᶠ h in 𝓝[>] (0:ℝ), ContDiff ℝ 1 (f h) ∧
      tsupport (f h) ⊆ Metric.ball (0:ℂ) 1 ∧ ∀ z, f h z ∈ Icc (0:ℝ) 1) →
    (∀ z, Tendsto (fun h => f h z) (𝓝[>] (0:ℝ)) (𝓝 (K.indicator (fun _ => (1:ℝ)) z))) →
    let A := ∫ z, K.indicator tauWeight z ∂diskArea
    ∀ c < Real.sqrt (4*π)*Real.sqrt (A*(1+A)), ∀ᶠ h in 𝓝[>] (0:ℝ),
      c ≤ ∫ z, Real.sqrt (planeEnergy (f h) z) * Real.sqrt (tauWeight z) ∂diskArea

theorem level_perimeter_of_isoperimetry (geom : DiskIsoperimetry) : LevelPerimeter := by
  intro g cg hs _
  filter_upwards [(variation_mono cg hs).ae_differentiableAt] with t ht
  intro ht0
  let K := {z : ℂ | t ≤ g z}
  have hk : K ⊆ tsupport g := fun z hz => subset_tsupport g (ne_of_gt (ht0.trans_le hz))
  have ck : IsCompact K := (tau_on_support hs).2.of_isClosed_subset
    (isClosed_le continuous_const cg.continuous) hk
  obtain ⟨γ,hγ⟩ := ramp_family ht0
  let f := fun (h : ℝ) (z : ℂ) => γ h (g z) / (h/(1+h))
  have hf : ∀ᶠ h in 𝓝[>] (0:ℝ), ContDiff ℝ 1 (f h) ∧
      tsupport (f h) ⊆ Metric.ball (0:ℂ) 1 ∧ ∀ z, f h z ∈ Icc (0:ℝ) 1 := by
    filter_upwards [hγ, Ioo_mem_nhdsGT ht0] with h H hh
    have hh0 := hh.1
    exact ramp_compact cg hs H.1 (H.2.2.2.1 0 (sub_nonneg.mpr hh.2.le)) (by positivity) H.2.1
  have lim (z : ℂ) : Tendsto (fun h => f h z) (𝓝[>] (0:ℝ))
      (𝓝 (K.indicator (fun _ => (1:ℝ)) z)) := by
    apply tendsto_const_nhds.congr'
    by_cases hz : t ≤ g z
    · rw [indicator_of_mem (show z ∈ K from hz)]
      filter_upwards [hγ, Ioo_mem_nhdsGT ht0] with h H hh
      have hh0 := hh.1
      simp only [f, H.2.2.2.2 _ hz, div_self (show h/(1+h) ≠ 0 by positivity)]
    · rw [indicator_of_not_mem (show z ∉ K from hz)]
      filter_upwards [hγ, Ioo_mem_nhdsGT (sub_pos.mpr (lt_of_not_ge hz))] with h H hh
      have hw : g z ≤ t-h := by linarith only [hh.2]
      simp only [f, H.2.2.2.1 _ hw, zero_div]
  have ha : (∫ z, K.indicator tauWeight z ∂diskArea) = closedTail g t := by
    simp only [K, indicator, mem_setOf_eq, closedTail]
  have hi := geom K ck (hk.trans hs) f hf lim
  dsimp only at hi
  rw [ha] at hi
  apply le_of_forall_lt_imp_le_of_dense
  intro c hc
  apply ge_of_tendsto (ramp_slope_limit ht)
  filter_upwards [hi c hc, hγ, hf, Ioo_mem_nhdsGT ht0] with h hlow H hh hh'
  have hh0 := hh'.1
  have hr : 0 < h/(1+h) := by positivity
  exact hlow.trans (variation_band cg hs hh.1 hh.2.1 (sub_lt_self t hh0) hr
    (ramp_energy cg H.1 H.2.2.1 H.2.2.2.1 H.2.2.2.2 hr))

#print axioms level_perimeter_of_isoperimetry
end Helson
