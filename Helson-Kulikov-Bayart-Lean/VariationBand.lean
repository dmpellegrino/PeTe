import Variation

noncomputable section
namespace Helson
open MeasureTheory

theorem variation_band {g f : ℂ → ℝ} (cg : ContDiff ℝ 1 g)
    (hs : tsupport g ⊆ Metric.ball (0:ℂ) 1) (cf : ContDiff ℝ 1 f)
    (ht : tsupport f ⊆ Metric.ball (0:ℂ) 1) {a b r : ℝ} (hab : a < b) (_hr : 0 < r)
    (h : ∀ z, Real.sqrt (planeEnergy f z) ≤
      if a < g z ∧ g z ≤ b then Real.sqrt (planeEnergy g z) / r else 0) :
    (∫ z, Real.sqrt (planeEnergy f z) * Real.sqrt (tauWeight z) ∂diskArea) ≤
      (diskVariation g b - diskVariation g a) / r := by
  have ia := variation_level_integrable cg hs a
  have ib := variation_level_integrable cg hs b
  unfold diskVariation
  rw [← integral_sub ib ia, ← integral_div]
  apply integral_mono (variation_integrable cf ht) ((ib.sub ia).div_const r)
  intro z
  dsimp only [Pi.sub_apply]
  refine (mul_le_mul_of_nonneg_right (h z) (Real.sqrt_nonneg _)).trans_eq ?_
  rcases le_or_gt (g z) a with hl|hl
  · simp [hl, hl.trans hab.le, not_lt.mpr hl]
  by_cases hu : g z ≤ b
  · simp [hu, hl, not_le.mpr hl, div_mul_eq_mul_div]
  · simp [hu, not_le.mpr hl]

#print axioms variation_band
end Helson
