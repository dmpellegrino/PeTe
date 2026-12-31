import RosWeightedFiniteAzuma
open Finset
namespace RosWeighted
noncomputable section

theorem rpow_difference_bound (p x y H : ℝ) (hp : 1 ≤ p) (hx : 0 ≤ x)
    (hxy : x ≤ y) (hyH : y ≤ H) :
    y^p-x^p ≤ p*H^(p-1)*(y-x) := by
  have hy : 0 ≤ y := hx.trans hxy
  rcases eq_or_lt_of_le hy with hy0 | hy0
  · have hx0 : x = 0 := by linarith
    simp [hx0,← hy0]
  · have ht : -1 ≤ x/y-1 := by linarith [div_nonneg hx hy]
    have h := one_add_mul_self_le_rpow_one_add ht hp
    rw [show 1+(x/y-1)=x/y by ring,Real.div_rpow hx hy] at h
    have hyp : 0 < y^p := Real.rpow_pos_of_pos hy0 _
    have hh := (le_div_iff₀ hyp).mp h
    have hye : y^p = y^(p-1)*y := by
      rw [← Real.rpow_add_one hy0.ne',show p-1+1=p by ring]
    have h1 : y^p-x^p ≤ p*y^(p-1)*(y-x) := by
      rw [hye] at hh ⊢
      have he : (1+p*(x/y-1))*(y^(p-1)*y) =
          y^(p-1)*y-p*y^(p-1)*(y-x) := by field_simp; ring
      rw [he] at hh
      linarith
    have h2 := Real.rpow_le_rpow hy hyH (by linarith : 0 ≤ p-1)
    exact h1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 (by linarith)) (sub_nonneg.mpr hxy))

theorem rpow_abs_difference_bound (p x y H : ℝ) (hp : 1 ≤ p)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hxH : x ≤ H) (hyH : y ≤ H) :
    |x^p-y^p| ≤ p*H^(p-1)*|x-y| := by
  rcases le_total x y with h | h
  · rw [abs_of_nonpos (sub_nonpos.mpr (Real.rpow_le_rpow hx h (by linarith))),
      abs_of_nonpos (sub_nonpos.mpr h)]
    simpa only [neg_sub] using rpow_difference_bound p x y H hp hx h hyH
  · rw [abs_of_nonneg (sub_nonneg.mpr (Real.rpow_le_rpow hy h (by linarith))),
      abs_of_nonneg (sub_nonneg.mpr h)]
    exact rpow_difference_bound p y x H hp hy h hxH

def truncatedNormPower {E : Type} [Norm E] (p H : ℝ) (z : E) : ℝ :=
  (min ‖z‖ H)^p

theorem truncatedNormPower_eq {E : Type} [SeminormedAddCommGroup E] (p H : ℝ) (hp : 0 ≤ p) (hH : 0 ≤ H) (z : E) :
    truncatedNormPower p H z = min (‖z‖^p) (H^p) := by
  unfold truncatedNormPower
  rcases le_total ‖z‖ H with h | h
  · rw [min_eq_left h,min_eq_left (Real.rpow_le_rpow (norm_nonneg _) h hp)]
  · rw [min_eq_right h,min_eq_right (Real.rpow_le_rpow hH h hp)]

theorem truncatedNormPower_lipschitz {E : Type} [SeminormedAddCommGroup E]
    (p H : ℝ) (hp : 1 ≤ p) (hH : 0 ≤ H) (z w : E) :
    |truncatedNormPower p H z-truncatedNormPower p H w| ≤ p*H^(p-1)*‖z-w‖ := by
  unfold truncatedNormPower
  refine (rpow_abs_difference_bound p _ _ H hp (le_min (norm_nonneg _) hH)
    (le_min (norm_nonneg _) hH) (min_le_right _ _) (min_le_right _ _)).trans ?_
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (by linarith) (Real.rpow_nonneg hH _))
  exact (abs_min_sub_min_le_max ‖z‖ H ‖w‖ H).trans (by
    rw [sub_self,abs_zero,max_eq_left (abs_nonneg _)]
    exact abs_norm_sub_norm_le z w)

#print axioms truncatedNormPower_eq
#print axioms truncatedNormPower_lipschitz
end
end RosWeighted
