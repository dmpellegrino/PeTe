import PolynomialKernel
noncomputable section
namespace Helson
open Real
variable {κ : ℝ}

theorem mazur_unscale (κ : ℝ) (z : ℂ) :
    ((‖z‖^(1-κ/2) : ℝ) : ℂ)*mazur κ z = z := by
  by_cases hz : z = 0
  · simp [hz,mazur]
  rw [mazur,mazurFactor,← mul_assoc,← Complex.ofReal_mul,
    ← rpow_add (norm_pos_iff.mpr hz),show 1-κ/2+(κ/2-1) = 0 by ring,rpow_zero,
    Complex.ofReal_one,one_mul]

theorem inverse_scale_gap (hk : 1 < κ) (hu : κ ≤ 2) {a b : ℝ} (hb : 0 ≤ b) (h : b ≤ a) :
    (a^(1-κ/2) - b^(1-κ/2))*b^(κ/2) ≤ a^(1-κ/2)*(a^(κ/2) - b^(κ/2)) := by
  have ha := hb.trans h
  have hd : 0 ≤ 1-κ/2 := by linarith
  have he : 0 ≤ κ-1 := by linarith
  have h₁ := rpow_le_rpow hb h hd
  have h₂ := rpow_le_rpow hb h he
  have eq (t : ℝ) (ht : 0 ≤ t) : t^(κ/2) = t^(1-κ/2) * t^(κ-1) := by
    rw [← rpow_add_of_nonneg ht hd he,show 1-κ/2+(κ-1) = κ/2 by ring]
  rw [eq a ha,eq b hb]
  have h₃ := mul_nonneg (sq_nonneg (a^(1-κ/2)-b^(1-κ/2))) (rpow_nonneg hb (κ-1))
  have h₄ := mul_le_mul_of_nonneg_left h₂ (sq_nonneg (a^(1-κ/2)))
  linarith only [h₃,h₄]

theorem mazur_inverse_ordered (hk : 1 < κ) (hu : κ ≤ 2) (u v : ℂ) (h : ‖v‖ ≤ ‖u‖) :
    ‖u-v‖ ≤ 2*‖u‖^(1-κ/2)*‖mazur κ u - mazur κ v‖ := by
  let A := ‖u‖^(1-κ/2)
  let B := ‖v‖^(1-κ/2)
  have hA : 0 ≤ A := rpow_nonneg (norm_nonneg _) _
  have hB : B ≤ A := rpow_le_rpow (norm_nonneg _) h (by linarith)
  have e : u-v = (A:ℂ)*(mazur κ u-mazur κ v) + ((A-B:ℝ):ℂ)*mazur κ v := by
    rw [Complex.ofReal_sub,mul_sub,sub_mul]
    unfold A B
    rw [mazur_unscale,mazur_unscale]
    ring
  have hr := (le_abs_self _).trans (abs_norm_sub_norm_le (mazur κ u) (mazur κ v))
  rw [mazur_norm,mazur_norm,mazur_size hk (norm_nonneg _),mazur_size hk (norm_nonneg _)] at hr
  have hg := (inverse_scale_gap hk hu (norm_nonneg _) h).trans (mul_le_mul_of_nonneg_left hr hA)
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_of_nonneg hA,
    Real.norm_of_nonneg (sub_nonneg.mpr hB),mazur_norm,mazur_size hk (norm_nonneg _)]
  unfold A B
  linarith only [hg]

theorem mazur_inverse_bound (hk : 1 < κ) (hu : κ ≤ 2) (u v : ℂ) :
    ‖u-v‖ ≤ 2*(max ‖u‖ ‖v‖)^(1-κ/2)*‖mazur κ u - mazur κ v‖ := by
  rcases le_total ‖v‖ ‖u‖ with h|h
  · rw [max_eq_left h]
    exact mazur_inverse_ordered hk hu u v h
  rw [max_eq_right h,norm_sub_rev u v,norm_sub_rev (mazur κ u) (mazur κ v)]
  exact mazur_inverse_ordered hk hu v u h

#print axioms mazur_inverse_bound
end Helson
