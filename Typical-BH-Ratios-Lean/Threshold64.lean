import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith

namespace TypicalBH
open Filter Real Topology

theorem threshold64 {x y C : ℝ} (hxy : x < y) :
    ∀ᶠ m : ℕ in atTop, √(1/log m)*C+x ≤ √(1-1/log m)*y ∧
      0 < 1/log m ∧ 1/log m < 1 := by
  have hl : Tendsto (fun m : ℕ => log m) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have ht : Tendsto (fun m : ℕ => 1/log m) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hl
  have ha := (ht.sqrt.mul_const C).add_const x
  have hb := (ht.const_sub 1).sqrt.mul_const y
  rw [sqrt_zero, zero_mul, zero_add] at ha
  rw [sub_zero, sqrt_one, one_mul] at hb
  filter_upwards [ha.eventually_lt hb hxy, hl.eventually (eventually_gt_atTop 0),
    ht.eventually (gt_mem_nhds zero_lt_one)] with m h h0 h1
  exact ⟨h.le, one_div_pos.mpr h0, h1⟩

#print axioms threshold64
end TypicalBH
