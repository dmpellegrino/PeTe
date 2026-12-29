import FixedD
import RatioBoundD
import LimitD
import SeparatedD
namespace TypicalBH
open MeasureTheory Real Radial Filter Topology

theorem theoremD (d : ℕ → ℕ) [∀ m, NeZero (d m)] :
    (∀ η : ℝ, 0 < η → Tendsto (fun m => tailD m (d m) η) atTop (𝓝 0)) ↔
      Tendsto d atTop atTop := by
  refine ⟨necessityD d,?_⟩
  intro hd η hη
  obtain ⟨r,hr,hs⟩ := separatedD
  obtain ⟨hl,hN⟩ := limitD d hd r
  refine Metric.tendsto_nhds.mpr ?_
  intro ε he
  have hp : 0 < ε/2 := half_pos he
  filter_upwards [eventually_gt_atTop 0,hd.eventually (hs _ hp),
    hl.eventually (gt_mem_nhds hη),hN.eventually (gt_mem_nhds hp)] with m hm hsmall hb hn
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (show 0 ≤ tailD m (d m) η from measureReal_nonneg)]
  have h1 := radiusD (ι := ↥(full m (d m))) one_pos
  simp only [Fintype.card_coe,one_pow,mul_one] at h1
  have h2 := hsmall m hm
  have h3 := add_lt_add_of_lt_of_le (h1.trans_lt hn) h2
  rw [add_halves] at h3
  refine lt_of_le_of_lt ((transferD (n := d m) hm (Set.Ioi η) measurableSet_Ioi).le.trans ?_) h3
  refine (measureReal_mono ?_ (measure_ne_top _ _)).trans (measureReal_union_le _ _)
  intro a ha
  by_cases h : 1 < |2*‖a‖^2 / ((full m (d m)).card:ℝ) - 1|
  · exact Or.inl h
  right
  change realSupD (√2 • a) / √((full m (d m)).card:ℝ) ≤ r*√(d m)
  apply le_of_not_gt
  intro hsup
  have hk : 2*‖a‖^2 / ((full m (d m)).card:ℝ) ≤ 2 := by
    linarith only [(abs_le.mp (not_lt.mp h)).2]
  exact (not_lt_of_ge ((ratioBoundD hm hr a hk hsup).trans hb.le)) ha

#print axioms theoremD
end TypicalBH
