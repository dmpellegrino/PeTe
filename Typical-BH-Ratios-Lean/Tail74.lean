import SphereD
import OneD
namespace TypicalBH
open MeasureTheory Real Radial Filter Topology

theorem limsup74 {n : ℕ} [NeZero n] (hn : 2 ≤ n) {v : ℝ} (hv : 0 < v) :
    limsup (fun m => tailD m n v) atTop ≤ 16*((n:ℝ)+1)/v^2 := by
  apply le_of_forall_pos_le_add
  intro ε he
  rw [add_comm]
  exact limsup_le_of_le (isCoboundedUnder_le_of_le atTop
    (x := (0:ℝ)) (fun _ => measureReal_nonneg)) (upper74 hn hv he)

theorem sphereOneD {m : ℕ} (hm : 0 < m) (a : S (VecD m 1)) :
    sphereRatioD a = 1 := by
  apply oneD hm
  have h := a.property
  rw [Metric.mem_sphere,dist_zero_right] at h
  exact norm_ne_zero_iff.mp (by rw [h]; norm_num)

theorem tailOneD {m : ℕ} (hm : 0 < m) {v : ℝ} (hv : v < 1) :
    tailD m 1 v = 1 := by
  unfold tailD
  rw [show {a : S (VecD m 1) | v < sphereRatioD a} = Set.univ by
    ext a; simp [sphereOneD hm,hv]]
  rw [← gaussian_direction, Measure.real,Measure.map_apply measurable_direction
    MeasurableSet.univ,Set.preimage_univ,measure_univ,ENNReal.toReal_one]

theorem upperTightD (n : ℕ) [NeZero n] {ε : ℝ} (he : 0 < ε) :
    ∃ v : ℝ, 1 ≤ v ∧ ∀ᶠ m : ℕ in atTop, tailD m n v ≤ ε := by
  by_cases h : n = 1
  · subst n
    refine ⟨1,le_rfl,?_⟩
    filter_upwards [eventually_gt_atTop 0] with m hm
    unfold tailD
    rw [show {a : S (VecD m 1) | 1 < sphereRatioD a} = ∅ by ext a; simp [sphereOneD hm]]
    simpa using he.le
  have hn : 2 ≤ n := by have := NeZero.pos n; omega
  let v := max 1 (16*((n:ℝ)+1)/(ε/2))
  have hv : 1 ≤ v := le_max_left _ _
  have hp : 0 < v := by linarith
  have hk : 16*((n:ℝ)+1)/v^2 ≤ ε/2 := by
    rw [div_le_iff₀ (by positivity)]
    have hh := (div_le_iff₀ (half_pos he)).mp (show 16*((n:ℝ)+1)/(ε/2) ≤ v from le_max_right _ _)
    exact hh.trans (by rw [mul_comm v]; exact mul_le_mul_of_nonneg_left (by nlinarith) (by positivity))
  refine ⟨v,hv,?_⟩
  filter_upwards [upper74 hn hp (half_pos he)] with m hm
  linarith

#print axioms limsup74
#print axioms sphereOneD
#print axioms tailOneD
#print axioms upperTightD
end TypicalBH
