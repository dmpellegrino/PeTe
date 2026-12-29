import SmallBallD
import Lemma72
namespace TypicalBH
open MeasureTheory Real Radial Filter Topology
noncomputable section

def realRatioD {m n : ℕ} (a : VecD m n) :=
  let q := 2*(m:ℝ)/(m+1)
  (∑ i, |a i|^q)^(1/q) / realSupD a

theorem upperRatioD {n : ℕ} (hn : 2 ≤ n) {v ε : ℝ} (hv : 0 < v) (he : 0 < ε) :
    ∀ᶠ m : ℕ in atTop,
    (gaussian (VecD m n)).real {a | v < realRatioD (√2 • a)} ≤
      ε + 16*((n:ℝ)+1)/v^2 := by
  let _ : NeZero n := ⟨by omega⟩
  filter_upwards [eventually_gt_atTop (0:ℕ),
    (lemma72 hn (show (0:ℝ) < 1 by norm_num)).eventually (gt_mem_nhds he)] with m hm hl
  have hs := smallBallD hm hn (u := 2/v) (by positivity)
  rw [show 4*((n:ℝ)+1)*(2/v)^2 = 16*((n:ℝ)+1)/v^2 by ring] at hs
  refine le_trans ?_ (add_le_add (le_of_lt hl) hs)
  refine (measureReal_mono ?_ (measure_ne_top _ _)).trans (measureReal_union_le _ _)
  intro a ha
  let b := √2 • a
  by_cases h : 1 < |numeratorD b - 1|
  · exact Or.inl h
  right
  change realSupD b ≤ 2/v*√((full m n).card:ℝ)
  by_contra! hb
  have hp : 0 < realSupD b := lt_of_le_of_lt (by positivity) hb
  have hN : 0 < ((full m n).card:ℝ) := by rw [← Fintype.card_coe]; positivity
  have hk : numeratorD b ≤ 2 := by linarith [(abs_le.mp (not_lt.mp h)).2]
  unfold numeratorD at hk
  change v < realRatioD b at ha
  unfold realRatioD at ha
  dsimp only at hk ha
  have h1 := (div_le_iff₀ (sqrt_pos.mpr hN)).mp hk
  have h2 := (lt_div_iff₀ hp).mp ha
  rw [div_mul_eq_mul_div,div_lt_iff₀ hv] at hb
  linarith only [h1,h2,hb]
#print axioms upperRatioD
end
end TypicalBH
