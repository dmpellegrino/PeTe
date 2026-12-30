import SobolevTails

noncomputable section
namespace Helson
open MeasureTheory

def diskVariation (g : ℂ → ℝ) (t : ℝ) :=
  ∫ z, (if g z ≤ t then Real.sqrt (planeEnergy g z) * Real.sqrt (tauWeight z) else 0) ∂diskArea

theorem variation_integrable {g : ℂ → ℝ} (cg : ContDiff ℝ 1 g)
    (hs : tsupport g ⊆ Metric.ball (0:ℂ) 1) :
    Integrable (fun z => Real.sqrt (planeEnergy g z) * Real.sqrt (tauWeight z)) diskArea := by
  obtain ⟨ct,hc⟩ := tau_on_support hs
  have hd := cg.continuous_fderiv le_rfl
  have ce : Continuous (planeEnergy g) :=
    ((hd.clm_apply continuous_const).pow 2).add ((hd.clm_apply continuous_const).pow 2)
  have hi : IntegrableOn (fun z => Real.sqrt (planeEnergy g z) * Real.sqrt (tauWeight z))
      (tsupport g) volume :=
    (ce.sqrt.continuousOn.mul ct.sqrt).integrableOn_compact hc
  apply (hi.integrable_indicator (isClosed_tsupport g).measurableSet).integrableOn.congr
  filter_upwards with z
  by_cases hz : z ∈ tsupport g
  · exact Set.indicator_of_mem hz _
  · simp [hz, planeEnergy, fderiv_of_not_mem_tsupport ℝ hz]

theorem variation_level_integrable {g : ℂ → ℝ} (cg : ContDiff ℝ 1 g)
    (hs : tsupport g ⊆ Metric.ball (0:ℂ) 1) (t : ℝ) :
    Integrable (fun z => if g z ≤ t then Real.sqrt (planeEnergy g z) *
      Real.sqrt (tauWeight z) else 0) diskArea :=
  (variation_integrable cg hs).indicator (measurableSet_le cg.continuous.measurable measurable_const)

theorem variation_mono {g : ℂ → ℝ} (cg : ContDiff ℝ 1 g)
    (hs : tsupport g ⊆ Metric.ball (0:ℂ) 1) : Monotone (diskVariation g) := by
  intro a b hab
  apply integral_mono (variation_level_integrable cg hs a) (variation_level_integrable cg hs b)
  intro z
  by_cases h : g z ≤ a
  · simp only [if_pos h, if_pos (h.trans hab), le_refl]
  · simp only [if_neg h]
    split
    · positivity
    · exact le_rfl

theorem variation_bounds {g : ℂ → ℝ} (cg : ContDiff ℝ 1 g)
    (hs : tsupport g ⊆ Metric.ball (0:ℂ) 1) (t : ℝ) :
    0 ≤ diskVariation g t ∧ diskVariation g t ≤
      (∫ z, Real.sqrt (planeEnergy g z) * Real.sqrt (tauWeight z) ∂diskArea) := by
  constructor
  · apply integral_nonneg
    intro z
    change 0 ≤ if g z ≤ t then Real.sqrt (planeEnergy g z) * Real.sqrt (tauWeight z) else 0
    split
    · positivity
    · exact le_rfl
  · apply integral_mono (variation_level_integrable cg hs t) (variation_integrable cg hs)
    intro z
    dsimp only
    split_ifs
    · exact le_rfl
    · positivity

#print axioms variation_integrable
#print axioms variation_level_integrable
#print axioms variation_mono
#print axioms variation_bounds
end Helson
