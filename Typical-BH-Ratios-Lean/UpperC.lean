import ChainSup
import AsymGrid
namespace TypicalBH
open Real MeasureTheory Radial Torus Filter
noncomputable section

def maxC {m n : ℕ} (a : Coeff (full m n)) :=
  supDisc (full m n) (coeffs a) / √((full m n).card:ℝ)

theorem upperChainC {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ m : ℕ in atTop, ∀ n : ℕ, 2 ≤ n →
      let J := (1+δ)*height m n
      ∀ s : ℝ, 0 ≤ s → J ≤ s^2 →
        (gaussian (Coeff (full m n))).real {a | (1+32/log m)*s < maxC a} ≤
          3*exp (J-s^2) := by
  filter_upwards [asymGrid hδ, eventually_ge_atTop 3] with m he hm
  rintro (_|d) hn
  · omega
  intro J s hs hj
  have hh := he (d+1) hn
  have hd : (d:ℝ)+1 ≤ height m (d+1) := by simpa using hh.2
  have hH : 0 < height m (d+1) := by linarith [Nat.cast_nonneg (α := ℝ) d]
  have hJ : height m (d+1) ≤ J := by unfold J; nlinarith
  have hp : 0 < log m := log_pos (by exact_mod_cast (show 1 < m by omega))
  have ha : 0 < meshFactor m d := by
    have hd0 : 0 < d := by omega
    unfold meshFactor
    rw [add_sub_cancel_right]
    positivity
  let r := 1/log m/meshFactor m d
  have hr : 0 < r := by unfold r; positivity
  have hc : (((⌈2*π/r⌉₊+1)^d : ℕ):ℝ) ≤ exp J := by
    rw [← log_le_log_iff (by positivity) (exp_pos _),log_exp]
    have hg := gridEntropy m (d+1) hm hn
    have h1 := hg.trans (add_le_add_right hh.1 _)
    rw [show J = height m (d+1) + δ*height m (d+1) by unfold J; ring]
    simpa only [r, meshFactor, Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel] using h1
  have ht := chainSup m ha hr (show (d:ℝ) ≤ s^2 by linarith)
    (by linarith [Nat.cast_nonneg (α := ℝ) d]) hj hc hs
  rw [sqrt_sq hs, show s+32*meshFactor m d*r*s = (1+32/log m)*s by
    unfold r; field_simp] at ht
  exact ht.trans (by linarith [exp_le_exp.mpr (show -(s^2) ≤ J-s^2 by linarith)])
#print axioms upperChainC
end
end TypicalBH

