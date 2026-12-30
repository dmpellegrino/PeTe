import LevelOrder

noncomputable section
namespace Helson
open MeasureTheory Filter Set
open scoped Topology

/-- In the comparison at a fixed height y only the lower height needs to
move. This avoids any assumption about the measure of a level surface. -/
theorem order_of_small_errors {p : ℝ} {u : ℂ → ℝ}
    (h : ∀ x y : ℝ, 0 < x → x < y → (∃ z, ‖z‖ < 1 ∧ y < u z) →
      ∀ a : ℝ, 0 < a → a ≤ 1 → x+2*a ≤ y →
        y^(1/p) * (1+layerTail u y) ≤ (x+2*a)^(1/p) * (1+layerTail u x)) :
    LevelMonotone p u := by
  intro x y hx hxy hz
  rcases hxy.eq_or_lt with he|he
  · rw [he]
  let F := fun a : ℝ => (x+2*a)^(1/p) * (1+layerTail u x)
  have hc : ContinuousAt F 0 := by
    unfold F
    apply ContinuousAt.mul _ continuousAt_const
    apply ContinuousAt.rpow_const (by fun_prop)
    exact Or.inl (by simpa using hx.ne')
  have hh : ∀ᶠ a in 𝓝[>] (0:ℝ), y^(1/p) * (1+layerTail u y) ≤ F a := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds zero_lt_one),
      mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (show 0 < (y-x)/2 by linarith))] with a ha ha' ha''
    exact h x y hx he hz a ha (le_of_lt ha') (by
      have : a < (y-x)/2 := ha''
      linarith)
  have H := ge_of_tendsto (hc.tendsto.mono_left nhdsWithin_le_nhds) hh
  simpa [F] using H

#print axioms order_of_small_errors
end Helson
