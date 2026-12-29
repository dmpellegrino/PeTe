import CubeTailD
import Lower74
import TightD
import NecessityD
namespace TypicalBH
open MeasureTheory Real Radial Filter Topology

theorem lowerSphereD {n : ℕ} [NeZero n] (hn : 2 ≤ n) {v ε : ℝ} (hv : 0 < v) (he : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, (uniformSphere (volume : Measure (VecD m n))).real
      {a | sphereRatioD a ≤ v} ≤ ε + 4*(4:ℝ)^n*v^2 :=
  lower74 hn (fun _ _ _ hu => cubeTailD hu) hv he

theorem fixedD (n : ℕ) [NeZero n] {ε : ℝ} (he : 0 < ε) :
    ∃ u v : ℝ, 0 < u ∧ u < v ∧ ∀ᶠ m : ℕ in atTop,
      1-ε ≤ (uniformSphere (volume : Measure (VecD m n))).real
        {a | u ≤ sphereRatioD a ∧ sphereRatioD a ≤ v} := by
  by_cases h : n = 1
  · subst n
    refine ⟨1,2,one_pos,by norm_num,?_⟩
    filter_upwards [eventually_gt_atTop 0] with m hm
    rw [show {a : S (VecD m 1) | 1 ≤ sphereRatioD a ∧ sphereRatioD a ≤ 2} = Set.univ by
      ext a; simp [sphereOneD hm]]
    rw [← gaussian_direction,Measure.real,Measure.map_apply measurable_direction
      MeasurableSet.univ,Set.preimage_univ,measure_univ,ENNReal.toReal_one]
    linarith
  have hn : 2 ≤ n := by have := NeZero.pos n; omega
  exact tightD hn (fun _ _ hv hε => lowerSphereD hn hv hε) he

theorem necessityD (d : ℕ → ℕ) [∀ m, NeZero (d m)]
    (hz : ∀ u : ℝ, 0 < u → Tendsto (fun m => tailD m (d m) u) atTop (𝓝 0)) :
    Tendsto d atTop atTop := by
  refine necessityFromFixedD d ?_ hz
  intro n inst _
  obtain ⟨u,v,hu,_,h⟩ := fixedD n (show (0:ℝ) < 1/2 by norm_num)
  refine ⟨u/2,half_pos hu,?_⟩
  filter_upwards [h] with m hm
  rw [show (1:ℝ)-1/2 = 1/2 by norm_num] at hm
  unfold tailD
  rw [← gaussian_direction] at hm ⊢
  have : IsProbabilityMeasure ((gaussian (VecD m n)).map direction) :=
    Measure.isProbabilityMeasure_map measurable_direction.aemeasurable
  exact hm.trans (measureReal_mono (fun a ha => (half_lt_self hu).trans_le ha.1))

#print axioms lowerSphereD
#print axioms fixedD
#print axioms necessityD
end TypicalBH
