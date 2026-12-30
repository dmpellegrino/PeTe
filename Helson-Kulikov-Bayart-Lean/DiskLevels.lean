import CayleyTransfer
noncomputable section
namespace Helson
open MeasureTheory Set Filter Topology
open scoped Real

theorem disk_levels : LevelPerimeter := by
  intro g cg hs _
  obtain ⟨c,d₀,l,u,hc,hb₀⟩ := cay_box hs
  let d := max d₀ 1
  have hd : 0 < d := zero_lt_one.trans_le (le_max_right _ _)
  have hb : cayBox g c d l u := fun z hz =>
    ⟨⟨(hb₀ z hz).1.1,(hb₀ z hz).1.2.trans_le (le_max_left _ _)⟩,(hb₀ z hz).2⟩
  have box : ∀ z : ℂ, 0 < z.re → cayPull g z ≠ 0 →
      z.re ∈ Ioo c d ∧ z.im ∈ Ioo l u := by
    intro z hz he
    rw [cayPull,if_neg (cay_ne hz)] at he
    have hh := hb (cay z) (subset_tsupport g he)
    rwa [cay_inv (cay_ne hz)] at hh
  have H := xy_levels (cay_regular cg hs) hc hd box
  filter_upwards [H,(variation_mono cg hs).ae_differentiableAt] with t ht dt
  intro hp
  have e := ht hp
  rw [cay_mass cg hs hc hb hp,cay_variation cg hs hc hb,
    (dt.hasDerivAt.const_mul (2*√π)).deriv] at e
  exact le_of_mul_le_mul_left e (by positivity : 0 < 2*√π)

theorem disk_sobolev : DiskSobolev := sobolev_of_level_perimeter disk_levels

theorem disk_capacity : DiskCapacity := capacity_of_sobolev disk_sobolev

#print axioms disk_levels
#print axioms disk_sobolev
#print axioms disk_capacity
end Helson
