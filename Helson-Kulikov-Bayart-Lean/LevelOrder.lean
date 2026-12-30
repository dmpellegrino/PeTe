import CrossSign
import DiskValues
import LayerMass

noncomputable section
namespace Helson
open MeasureTheory Set

/-- Monotonicity below the supremum of u on the open disk. -/
def LevelMonotone (p : ℝ) (u : ℂ → ℝ) : Prop :=
  ∀ x y : ℝ, 0 < x → x ≤ y → (∃ z, ‖z‖ < 1 ∧ y < u z) →
    y^(1/p) * (1+layerTail u y) ≤ x^(1/p) * (1+layerTail u x)

theorem layerTail_witness {u : ℂ → ℝ} {y : ℝ} (h : 0 < layerTail u y) :
    ∃ z, ‖z‖ < 1 ∧ y < u z := by
  by_contra! he
  have hz : layerTail u y = 0 := by
    rw [layerTail, diskArea_open]
    apply integral_eq_zero_of_ae
    filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with z hz
    rw [Metric.mem_ball, dist_zero_right] at hz
    exact if_neg (not_lt_of_ge (he z hz))
  exact h.ne' hz

theorem layer_order {p : ℝ} (hp : 1 < p) {u : ℂ → ℝ} (ho : LevelMonotone p u) :
    TailOrder (-(1/p)) (fun x => layerTail u x - layerTail (diskV p) x) := by
  have he (x : ℝ) (hx : x ∈ Ioc (0:ℝ) 1) :
      (layerTail u x - layerTail (diskV p) x)/ x^(-(1/p)) =
      x^(1/p) * (1+layerTail u x) - 1 := by
    have hr : layerTail (diskV p) x = x^(-(1/p))-1 := disk_tail_value hp hx
    have ht := (Real.rpow_pos_of_pos hx.1 (1/p)).ne'
    rw [hr, Real.rpow_neg hx.1.le]
    field_simp
    ring
  intro x hx y hy hxy hd
  have hy' : 0 ≤ layerTail (diskV p) y := by
    apply integral_nonneg
    intro z
    change 0 ≤ if y < diskV p z then tauWeight z else 0
    split
    · unfold tauWeight; positivity
    · exact le_rfl
  have ht := layerTail_witness (hy'.trans_lt (sub_pos.mp hd))
  rw [he x hx,he y hy]
  linarith only [ho x y hx.1 hxy ht]

#print axioms layerTail_witness
#print axioms layer_order
end Helson
