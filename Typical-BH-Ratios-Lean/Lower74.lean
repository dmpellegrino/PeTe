import Tail74
namespace TypicalBH
open MeasureTheory Real Radial Filter Topology

theorem lower74 {n : ℕ} [NeZero n] (hn : 2 ≤ n)
    (ht : ∀ m : ℕ, 0 < m → ∀ u : ℝ, 0 < u →
      (gaussian (VecD m n)).real {a | u*√((full m n).card:ℝ) < realSupD (√2 • a)} ≤
        (4:ℝ)^n/u^2)
    {v ε : ℝ} (hv : 0 < v) (he : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, (uniformSphere (volume : Measure (VecD m n))).real
      {a | sphereRatioD a ≤ v} ≤ ε + 4*(4:ℝ)^n*v^2 := by
  filter_upwards [eventually_gt_atTop (0:ℕ),
    (lemma72 hn (show (0:ℝ) < 1/4 by norm_num)).eventually (gt_mem_nhds he)] with m hm hl
  have hu := ht m hm (1/(2*v)) (by positivity)
  rw [show (4:ℝ)^n / (1/(2*v))^2 = 4*4^n*v^2 by field_simp; ring] at hu
  have hz := smallBallD hm hn (u := 0) le_rfl
  simp only [zero_mul, zero_pow (by decide : 2 ≠ (0:ℕ)), mul_zero] at hz
  refine (transferD (n := n) hm (Set.Iic v) measurableSet_Iic).le.trans ?_
  have tri := (measureReal_union_le _ _).trans (add_le_add (le_of_lt hl) hu)
  have big := (measureReal_union_le _ _).trans (add_le_add hz tri)
  rw [zero_add] at big
  refine (measureReal_mono ?_ (measure_ne_top _ _)).trans big
  intro a ha
  let b := √2 • a
  by_cases hp : realSupD b ≤ 0
  · exact Or.inl hp
  right
  by_cases h : 1/4 < |numeratorD b - 1|
  · exact Or.inl h
  right
  have hn' : 0 < ((full m n).card:ℝ) := by rw [← Fintype.card_coe]; positivity
  have hN := sqrt_pos.mpr hn'
  have hlow : 1/2 < numeratorD b := by linarith [(abs_le.mp (not_lt.mp h)).1]
  change realRatioD b ≤ v at ha
  unfold realRatioD at ha
  unfold numeratorD at hlow
  dsimp only at ha hlow
  have h1 := (div_le_iff₀ (not_le.mp hp)).mp ha
  have h2 := (lt_div_iff₀ hN).mp hlow
  change 1/(2*v)*√((full m n).card:ℝ) < realSupD b
  rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
  linarith only [h1,h2]

#print axioms lower74
end TypicalBH
