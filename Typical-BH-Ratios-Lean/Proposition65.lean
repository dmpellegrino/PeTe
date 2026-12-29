import Applications
import Lower65
import Concentration65
import Lemma62
namespace TypicalBH
open Real Filter Torus Radial MeasureTheory
noncomputable section

theorem proposition65mean {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, ∀ n : ℕ, 2 ≤ n →
    |(∫ a, supDisc (full m n) (coeffs a) ∂gaussian (Coeff (full m n))) /
      √(((full m n).card:ℝ)*height m n) - 1| ≤ ε := by
  filter_upwards [lowerMean65 (fun _ _ => geometricBL _) he,lemma62mean he,scalePos65]
    with m hl hu hp
  intro n hn
  have a := (le_div_iff₀ (hp n hn)).mpr (hl n hn)
  have b := (div_le_iff₀ (hp n hn)).mpr (hu n hn)
  exact abs_le.mpr ⟨by linarith only [a],by linarith only [b]⟩

theorem proposition65tail {x ε : ℝ} (hx : 1 < x) (he : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, ∀ n : ℕ, 2 ≤ n →
    let p := (gaussian (Coeff (full m n))).real
      {a | x*√(((full m n).card:ℝ)*height m n) < supDisc (full m n) (coeffs a)}
    0 < p ∧ |log p / height m n + (x^2-1)| ≤ ε := by
  filter_upwards [lowerTail65 (fun _ _ => geometricBL _) hx he,lemma62tail hx he,
    uniformHeight65 (eventually_gt_atTop (0:ℝ))] with m hl hu hp
  intro n hn p
  have h : 0 < p := (exp_pos _).trans_le (hl n hn)
  have a := log_le_log (exp_pos _) (hl n hn)
  have b := log_le_log h (hu n hn)
  rw [log_exp] at a b
  have l : -(x^2-1+ε) ≤ log p / height m n := (le_div_iff₀ (hp n hn)).mpr a
  have u : log p / height m n ≤ -(x^2-1-ε) := (div_le_iff₀ (hp n hn)).mpr b
  exact ⟨h,abs_le.mpr ⟨by linarith only [l],by linarith only [u]⟩⟩

theorem proposition65prob {ε δ : ℝ} (he : 0 < ε) (hd : 0 < δ) :
    ∀ᶠ m : ℕ in atTop, ∀ n : ℕ, 2 ≤ n →
      (gaussian (Coeff (full m n))).real
        {a | ε ≤ |supDisc (full m n) (coeffs a) / √(((full m n).card:ℝ)*height m n) - 1|} ≤ δ := by
  let x := 1+ε/2
  let η := (x^2-1)/2
  have hx : 1 < x := by unfold x; linarith
  have ht : 0 < η := by unfold η; nlinarith
  have ha : 0 < x^2-1-η := by unfold η; nlinarith
  have h1 : 0 < 1-min (ε/2) (1/2) := by linarith [min_le_right (ε/2) (1/2)]
  have h2 : 1-min (ε/2) (1/2) < 1 := sub_lt_self _ (lt_min (by positivity) (by norm_num))
  filter_upwards [scalePos65,lowerLevel65 (fun _ _ => geometricBL _) h1 h2 (half_pos hd),
    lemma62tail hx ht, upperSmall65 ha (half_pos hd)] with m hs hl hu hb
  intro n hn
  exact concentration65 (f := fun a => supDisc (full m n) (coeffs a))
    (hs n hn) he (hl n hn) ((hu n hn).trans (hb n hn))

#print axioms proposition65mean
#print axioms proposition65tail
#print axioms proposition65prob
end
end TypicalBH
