import RosWeightedPhaseTransfer
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Int.Interval
open Finset
namespace RosWeighted
noncomputable section

/-- Signed integer code of rounding towards zero. -/
def roundingCode (d x : ℝ) : ℤ :=
  if 0 ≤ x then ⌊x/d⌋ else -⌊(-x)/d⌋

def roundTowardZero (d x : ℝ) : ℝ := d * (roundingCode d x : ℝ)

theorem round_nonneg_bounds (d x : ℝ) (hd : 0 < d) (hx : 0 ≤ x) :
    0 ≤ roundTowardZero d x ∧ roundTowardZero d x ≤ x ∧
    x - roundTowardZero d x < d := by
  have hf := Int.floor_le (x/d)
  have hg := Int.lt_floor_add_one (x/d)
  have hz : (0:ℤ) ≤ ⌊x/d⌋ := Int.floor_nonneg.mpr (div_nonneg hx hd.le)
  simp only [roundTowardZero,roundingCode,if_pos hx]
  refine ⟨mul_nonneg hd.le (by exact_mod_cast hz), ?_, ?_⟩
  · have hh := (le_div_iff₀ hd).mp hf
    linarith [mul_comm d (⌊x/d⌋:ℝ)]
  · have hh := (div_lt_iff₀ hd).mp hg
    linarith [mul_comm d (⌊x/d⌋:ℝ)]

theorem round_neg (d x : ℝ) (hx : x < 0) :
    roundTowardZero d x = -roundTowardZero d (-x) := by
  simp [roundTowardZero,roundingCode,not_le.mpr hx,neg_nonneg.mpr hx.le]

theorem round_abs_error (d x : ℝ) (hd : 0 < d) :
    |roundTowardZero d x| ≤ |x| ∧ |x-roundTowardZero d x| < d := by
  by_cases hx : 0 ≤ x
  · obtain ⟨h1,h2,h3⟩ := round_nonneg_bounds d x hd hx
    rw [abs_of_nonneg h1,abs_of_nonneg hx,abs_of_nonneg (sub_nonneg.mpr h2)]
    exact ⟨h2,h3⟩
  · have hn : x < 0 := lt_of_not_ge hx
    obtain ⟨h1,h2,h3⟩ := round_nonneg_bounds d (-x) hd (neg_nonneg.mpr hn.le)
    rw [round_neg d x hn,abs_neg,abs_of_nonneg h1,abs_of_neg hn]
    have he : x - -roundTowardZero d (-x) = -(-x-roundTowardZero d (-x)) := by ring
    rw [he,abs_neg,abs_of_nonneg (sub_nonneg.mpr h2)]
    exact ⟨h2,h3⟩

theorem roundingCode_mem (d x B : ℝ) (hd : 0 < d) (hx : |x| ≤ B) :
    roundingCode d x ∈ Icc (-⌊B/d⌋) ⌊B/d⌋ := by
  have hB := (abs_nonneg x).trans hx
  have hn : (0:ℤ) ≤ ⌊B/d⌋ := Int.floor_nonneg.mpr (div_nonneg hB hd.le)
  by_cases h : 0 ≤ x
  · have hh : x ≤ B := by simpa [abs_of_nonneg h] using hx
    have h0 : (0:ℤ) ≤ ⌊x/d⌋ := Int.floor_nonneg.mpr (div_nonneg h hd.le)
    simp only [roundingCode,if_pos h,mem_Icc]
    exact ⟨by omega, Int.floor_mono (div_le_div_of_nonneg_right hh hd.le)⟩
  · have hh : -x ≤ B := by simpa [abs_of_neg (lt_of_not_ge h)] using hx
    have h0 : (0:ℤ) ≤ ⌊(-x)/d⌋ := Int.floor_nonneg.mpr (div_nonneg (by linarith) hd.le)
    have hm := Int.floor_mono (div_le_div_of_nonneg_right hh hd.le)
    simp only [roundingCode,if_neg h,mem_Icc]
    exact ⟨by omega,by omega⟩

theorem round_sq_le (d x : ℝ) (hd : 0 < d) :
    (roundTowardZero d x)^2 ≤ x^2 := by
  have h := (round_abs_error d x hd).1
  nlinarith [abs_nonneg (roundTowardZero d x),abs_nonneg x,sq_abs x,sq_abs (roundTowardZero d x)]

#print axioms round_abs_error
#print axioms roundingCode_mem
#print axioms round_sq_le
end
end RosWeighted
