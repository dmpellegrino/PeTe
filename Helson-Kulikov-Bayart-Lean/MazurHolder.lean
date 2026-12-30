import PolynomialKernel
noncomputable section
namespace Helson
open Real
variable {κ : ℝ}

theorem mazur_ordered_lip (hk : 1 < κ) (hu : κ ≤ 2) {u v : ℂ} (h : ‖v‖ ≤ ‖u‖) :
    ‖mazur κ u - mazur κ v‖ ≤ 2 * mazurFactor κ ‖u‖ * ‖u-v‖ := by
  let A := mazurFactor κ ‖u‖
  let B := mazurFactor κ ‖v‖
  have ha : 0 ≤ A := Real.rpow_nonneg (norm_nonneg _) _
  have hd : ‖u‖ - ‖v‖ ≤ ‖u-v‖ := (le_abs_self _).trans (abs_norm_sub_norm_le u v)
  have h1 := mul_le_mul_of_nonneg_left hd ha
  have h2 : B * ‖v‖ ≤ A * ‖u‖ := by
    unfold A B
    rw [mazur_size hk (norm_nonneg _),mazur_size hk (norm_nonneg _)]
    exact Real.rpow_le_rpow (norm_nonneg _) h (by linarith)
  have h3 : |B-A| * ‖v‖ ≤ A*‖u-v‖ := by
    rcases (norm_nonneg v).eq_or_lt with hv|hv
    · rw [← hv,mul_zero]
      exact mul_nonneg ha (norm_nonneg _)
    have hba : A ≤ B := Real.rpow_le_rpow_of_nonpos hv h (by linarith)
    rw [abs_of_nonneg (sub_nonneg.mpr hba)]
    linarith only [h1,h2]
  have he : mazur κ u - mazur κ v = (A:ℂ)*(u-v) - ((B-A : ℝ) : ℂ)*v := by
    rw [Complex.ofReal_sub]
    unfold mazur A B
    ring
  rw [he]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_of_nonneg ha,
    Real.norm_eq_abs]
  change _ ≤ 2*A*‖u-v‖
  linarith only [h3]

theorem mazur_scaled (hk : 1 < κ) (hu : κ ≤ 2) (u v : ℂ) :
    ‖mazur κ u - mazur κ v‖^2 ≤ 4 * (max ‖u‖ ‖v‖)^(κ-2) * ‖u-v‖^2 := by
  have h : ‖mazur κ u - mazur κ v‖ ≤ 2 * mazurFactor κ (max ‖u‖ ‖v‖) * ‖u-v‖ := by
    rcases le_total ‖v‖ ‖u‖ with h|h
    · rw [max_eq_left h]
      exact mazur_ordered_lip hk hu h
    · rw [max_eq_right h,norm_sub_rev,norm_sub_rev u v]
      exact mazur_ordered_lip hk hu h
  refine (pow_le_pow_left₀ (norm_nonneg _) h 2).trans_eq ?_
  rw [mul_pow,mul_pow,mazur_sq (le_max_of_le_left (norm_nonneg _))]
  norm_num

theorem mazur_holder (hk : 1 < κ) (hu : κ ≤ 2) (u v : ℂ) :
    ‖mazur κ u - mazur κ v‖^2 ≤ 4 * ‖u-v‖^κ := by
  by_cases he : u = v
  · subst v
    rw [sub_self,norm_zero]
    norm_num
    positivity
  have hd : 0 < ‖u-v‖ := norm_pos_iff.mpr (sub_ne_zero.mpr he)
  rcases le_total ‖u-v‖ (max ‖u‖ ‖v‖) with h|h
  · have hs := Real.rpow_le_rpow_of_nonpos hd h (show κ-2 ≤ 0 by linarith)
    refine (mazur_scaled hk hu u v).trans ?_
    rw [Real.rpow_sub hd,Real.rpow_two] at hs
    have ht := (le_div_iff₀ (sq_pos_of_pos hd)).mp hs
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left ht (by norm_num)
  · have h1 := Real.rpow_le_rpow (norm_nonneg u) ((le_max_left _ _).trans h)
      (show 0 ≤ κ by linarith)
    have h2 := Real.rpow_le_rpow (norm_nonneg v) ((le_max_right _ _).trans h)
      (show 0 ≤ κ by linarith)
    rw [← mazur_norm_sq hk] at h1 h2
    refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le _ _) 2).trans ?_
    nlinarith only [h1,h2,sq_nonneg (‖mazur κ u‖-‖mazur κ v‖)]

#print axioms mazur_scaled
#print axioms mazur_holder
end Helson
