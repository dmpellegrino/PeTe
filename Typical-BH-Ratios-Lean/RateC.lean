import Applications
import SandwichC
import Lower65
import Lemma62
import RareC
import SqueezeC
namespace TypicalBH
open Real Filter Topology MeasureTheory Torus Radial

theorem theoremCii {y ε : ℝ} (hy : 0 < y) (hy1 : y < 1) (he : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, ∀ n : ℕ, 2 ≤ n →
    let p := (uniformSphere (volume : Measure (Coeff (full m n)))).real
      {a | √(height m n) / ((full m n).card:ℝ)^(1/(2*(m:ℝ))) * sphereRatio m a < y}
    0 < p ∧ |log p / height m n + ((1/y)^2-1)| ≤ ε := by
  let A := (1/y)^2-1
  obtain ⟨δ,hδ,hm,hp,hu,hl⟩ := thresholdsC hy hy1 he
  obtain ⟨r,hr,hr1,hb⟩ := numeratorBoundC hδ
  have he' : 0 < ε/4 := by positivity
  filter_upwards [lowerTail65 (fun _ _ => geometricBL _) hp he', lemma62tail hm he',
    hb, rareC (A := A+ε) hr hr1, uniformHeight65 (squeezeC (a := A) he),
    uniformHeight65 (eventually_gt_atTop (0:ℝ)),eventually_gt_atTop (0:ℕ)]
    with m hlow hupp hnum hrare hs hh hm0
  intro n hn
  let _ : NeZero n := ⟨by omega⟩
  let Λ := full m n
  have hH := hh n hn
  have ht := transferC (Λ := Λ) hm0 (height m n) (Set.Iio y) measurableSet_Iio
  simp only [Set.mem_Iio] at ht
  dsimp only
  rw [ht]
  have hq := (hnum Λ).trans (hrare n hn)
  obtain ⟨h1,h2⟩ := sandwichC (m := m) (δ := δ) Λ hy hH
  apply hs n hn
  · refine le_trans ?_ ((hlow n hn).trans (h1.trans (add_le_add_right hq _)))
    exact exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by unfold A; linarith only [hu]) hH.le)
  · refine h2.trans (add_le_add ((hupp n hn).trans ?_) hq)
    exact exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by unfold A; linarith only [hl]) hH.le)

#print axioms theoremCii
end TypicalBH
