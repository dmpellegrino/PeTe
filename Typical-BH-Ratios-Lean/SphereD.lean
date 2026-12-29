import HomD
import MeasD
namespace TypicalBH
open MeasureTheory Real Radial Filter Topology
noncomputable section

def sphereRatioD {m n : ℕ} (a : S (VecD m n)) := realRatioD a.val

def tailD (m n : ℕ) [NeZero n] (v : ℝ) :=
  (uniformSphere (volume : Measure (VecD m n))).real {a | v < sphereRatioD a}

theorem transferD {m n : ℕ} [NeZero n] (hm : 0 < m) (B : Set ℝ) (hb : MeasurableSet B) :
    (uniformSphere (volume : Measure (VecD m n))).real {a | sphereRatioD a ∈ B} =
      (gaussian (VecD m n)).real {a | realRatioD (√2 • a) ∈ B} := by
  have h : Measurable (sphereRatioD (m := m) (n := n)) := measurableRatioD.comp measurable_subtype_coe
  unfold Measure.real
  have hB : MeasurableSet {a : S (VecD m n) | sphereRatioD a ∈ B} := h hb
  rw [← gaussian_direction, Measure.map_apply measurable_direction hB]
  apply congrArg ENNReal.toReal
  apply measure_congr
  have hn : ∀ᵐ a ∂gaussian (VecD m n), a ≠ 0 := by
    rw [ae_iff]
    apply withDensity_absolutelyContinuous
    simp
  filter_upwards [hn] with a ha
  change (realRatioD (direction a).val ∈ B) = (realRatioD (√2 • a) ∈ B)
  rw [direction_val ha,ratioScaleD hm _ (inv_pos.mpr (norm_pos_iff.mpr ha)),
    ratioScaleD hm _ (by positivity)]

theorem upper74 {n : ℕ} [NeZero n] (hn : 2 ≤ n) {v ε : ℝ} (hv : 0 < v) (he : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, tailD m n v ≤ ε + 16*((n:ℝ)+1)/v^2 := by
  filter_upwards [eventually_gt_atTop 0,upperRatioD hn hv he] with m hm h
  exact (transferD (n := n) hm (Set.Ioi v) measurableSet_Ioi).le.trans h

#print axioms transferD
#print axioms upper74
end
end TypicalBH
