import Upper68
import Lower68
noncomputable section
namespace Helson
open Real MvPolynomial MeasureTheory
variable {n m : ℕ} {r : ℝ}

def scaleConstant68 := √(max 1 upperConstant64)

theorem scale_upper68 (hr : 1 ≤ r) (hu : r ≤ 2) (hm0 : 0 < m)
    (P : MvPolynomial (Fin n) ℂ) (hm : P.IsHomogeneous m) :
    √(∑ j ∈ P.support, coeffMass64 (2/r-1) P j) ≤
      scaleConstant68 * (haarMass64 r P)^(1/r) / (m:ℝ)^((2/r-1)/4) := by
  have hn : 0 ≤ haarMass64 r P := integral_nonneg fun _ => rpow_nonneg (norm_nonneg _) _
  have hc : 0 ≤ max 1 upperConstant64 := zero_le_one.trans (le_max_left _ _)
  have h : (∑ j ∈ P.support, coeffMass64 (2/r-1) P j) ≤
      max 1 upperConstant64 * (haarMass64 r P)^(2/r) / (m:ℝ)^((2/r-1)/2) := by
    rcases hu.eq_or_lt with h|h
    · subst r
      rw [endpoint_two64]
      norm_num
      exact le_mul_of_one_le_left hn (le_max_left _ _)
    exact (upper68 hr h hm0 P hm).trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)) (by positivity))
  refine (Real.sqrt_le_sqrt h).trans_eq ?_
  rw [Real.sqrt_div (by positivity),Real.sqrt_mul hc,scaleConstant68,
    Real.sqrt_eq_rpow ((haarMass64 r P)^(2/r)),← Real.rpow_mul hn,
    Real.sqrt_eq_rpow ((m:ℝ)^((2/r-1)/2)),← Real.rpow_mul (by positivity : 0 ≤ (m:ℝ)),
    show 2/r*(1/2) = 1/r by ring,show (2/r-1)/2*(1/2) = (2/r-1)/4 by ring]

theorem helson_upper68 (hm0 : 0 < m) (P : MvPolynomial (Fin n) ℂ) (hm : P.IsHomogeneous m) :
    √(∑ j ∈ P.support, coeffMass64 1 P j) ≤
      scaleConstant68 * haarMass64 1 P / (m:ℝ)^((1:ℝ)/4) := by
  simpa [show (2:ℝ)-1 = 1 by norm_num] using scale_upper68 (r := 1) le_rfl (by norm_num) hm0 P hm
#print axioms scale_upper68
#print axioms helson_upper68
end Helson
