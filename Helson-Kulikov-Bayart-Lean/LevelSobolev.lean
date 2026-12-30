import Variation
import VariationIncrement
import DualLayer
import DualCauchy
import DiskSobolev

noncomputable section
namespace Helson
open MeasureTheory Filter Topology Set
open scoped Real

def LevelPerimeter : Prop :=
  ∀ g : ℂ → ℝ, ContDiff ℝ 1 g → tsupport g ⊆ Metric.ball (0:ℂ) 1 → (∀ z, 0 ≤ g z) →
  ∀ᵐ t : ℝ, 0 < t →
    Real.sqrt (4*π) * Real.sqrt (closedTail g t * (1+closedTail g t)) ≤
      deriv (diskVariation g) t

theorem sobolev_of_level_perimeter (geom : LevelPerimeter) : DiskSobolev := by
  intro g cg hs hg
  let c := ∫ z, g z * tauWeight z ∂diskArea
  have hc : 0 ≤ c := integral_nonneg fun z => mul_nonneg (hg z) (by unfold tauWeight; positivity)
  obtain ⟨B,hB⟩ := cg.continuous.bddAbove_range_of_hasCompactSupport (tau_on_support hs).2
  have hb : ∀ z, g z ≤ max B 1 := fun z => (show g z ≤ B from hB ⟨z,rfl⟩).trans (le_max_left _ _)
  have hr := zero_lt_one.trans_le (le_max_right B 1)
  obtain ⟨hi,he⟩ := dual_layer cg.continuous hs hg hr hb c hc
  have hq (t : ℝ) : 0 ≤ dualTail g c t := by
    apply integral_nonneg
    intro z
    change 0 ≤ if t ≤ g z then (g z + c) * tauWeight z else 0
    split
    · exact mul_nonneg (add_nonneg (hg z) hc) (by unfold tauWeight; positivity)
    · exact le_rfl
  have h0 := (variation_bounds cg hs 0).1
  have h1 := variation_bounds cg hs (max B 1)
  apply variation_increment hr (variation_mono cg hs) h0 h1.2 (h1.1.trans h1.2) hi hq
  · rw [he, pow_two]
  filter_upwards [geom g cg hs hg] with t ht
  intro ht0
  apply (mul_le_mul_of_nonneg_left (dual_cauchy cg.continuous hs hg ht0 c hc)
    (Real.sqrt_nonneg (4*π))).trans
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (ht ht0) (Real.sqrt_nonneg _)

#print axioms sobolev_of_level_perimeter
end Helson
