import RosWeightedRoundingBudget
import Mathlib.Analysis.SpecialFunctions.Log.Basic
open Finset
namespace RosWeighted
noncomputable section

def roundingAlphabet (d B : ℝ) : Finset ℤ := Icc (-⌊B/d⌋) ⌊B/d⌋

theorem roundingAlphabet_card (d B : ℝ) (hd : 0 < d) (hB : d ≤ B) :
    ((roundingAlphabet d B).card:ℝ) ≤ 3*(B/d) := by
  have h0 : 0 ≤ B/d := div_nonneg (by linarith) hd.le
  have h1 : 1 ≤ B/d := (le_div_iff₀ hd).mpr (by simpa)
  have hfloor : (0:ℤ) ≤ ⌊B/d⌋ := Int.floor_nonneg.mpr h0
  have hcard := Int.card_Icc_of_le (a := -⌊B/d⌋) (b := ⌊B/d⌋) (by omega)
  have hc : ((roundingAlphabet d B).card:ℝ) = 2*(⌊B/d⌋:ℝ)+1 := by
    unfold roundingAlphabet
    exact_mod_cast (show ((Icc (-⌊B/d⌋) ⌊B/d⌋).card:ℤ) = 2*⌊B/d⌋+1 by omega)
  rw [hc]
  linarith [Int.floor_le (B/d)]

theorem roundingAlphabet_nonempty (d B : ℝ) (hd : 0 < d) (hB : 0 ≤ B) :
    (roundingAlphabet d B).Nonempty := by
  have h : (0:ℤ) ≤ ⌊B/d⌋ := Int.floor_nonneg.mpr (div_nonneg hB hd.le)
  exact ⟨0,mem_Icc.mpr ⟨by omega,h⟩⟩

/-- Each complex value has two integer codes, hence at most
    the square of the alphabet's cardinality. -/
def roundingPairAlphabet (d B : ℝ) : Finset (ℤ × ℤ) :=
  (roundingAlphabet d B) ×ˢ (roundingAlphabet d B)

theorem roundingPair_mem (d B : ℝ) (hd : 0 < d) (z : ℂ) (hz : ‖z‖ ≤ B) :
    (roundingCode d z.re, roundingCode d z.im) ∈ roundingPairAlphabet d B := by
  apply mem_product.mpr
  exact ⟨roundingCode_mem d z.re B hd ((Complex.abs_re_le_norm z).trans hz),
    roundingCode_mem d z.im B hd ((Complex.abs_im_le_norm z).trans hz)⟩

theorem roundingPair_log_card (d B : ℝ) (hd : 0 < d) (hB : d ≤ B) :
    Real.log ((roundingPairAlphabet d B).card:ℝ) ≤
      2 * Real.log (3*(B/d)) := by
  have hp : (0:ℝ) < (roundingAlphabet d B).card := by
    exact_mod_cast (roundingAlphabet_nonempty d B hd (by linarith)).card_pos
  rw [roundingPairAlphabet,card_product,Nat.cast_mul,Real.log_mul (ne_of_gt hp) (ne_of_gt hp)]
  linarith [Real.log_le_log hp (roundingAlphabet_card d B hd hB)]

theorem rounding_mesh_log_card (B R j : ℝ) (hB : 0 < B) (hR : 0 < R) (hj : R ≤ j) :
    Real.log ((roundingPairAlphabet (B*(R/j)^2) B).card:ℝ) ≤
      2*Real.log 3 + 4*Real.log (j/R) := by
  have hj0 : 0 < j := hR.trans_le hj
  have hd : 0 < B*(R/j)^2 := by positivity
  have hr : 0 ≤ R/j := by positivity
  have hr1 : R/j ≤ 1 := (div_le_one hj0).mpr hj
  have hmesh : B*(R/j)^2 ≤ B := by nlinarith [mul_nonneg hB.le (show 0 ≤ 1-(R/j)^2 by nlinarith)]
  have h := roundingPair_log_card _ _ hd hmesh
  have he : B/(B*(R/j)^2) = (j/R)^2 := by field_simp <;> ring
  rw [he,Real.log_mul (by norm_num) (by positivity),Real.log_pow] at h
  linarith

#print axioms roundingPair_mem
#print axioms rounding_mesh_log_card
end
end RosWeighted
