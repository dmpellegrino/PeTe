import Mathlib.Analysis.MeanInequalities
import Mathlib.Tactic

/-! Finite weighted Minkowski estimate restoring the uniform cell
rounding error after continuous averaging. -/
noncomputable section
open scoped BigOperators

namespace FarmerJohnson.BoxMinkowski
variable {J : Type*} [Fintype J]

theorem weighted_root_bound (w a m : J → ℝ)
    (hw : ∀ j, 0≤w j) (ha : ∀ j, 0≤a j) (hm : ∀ j, 0≤m j)
    (p R H : ℝ) (hp : 1≤p) (hR : 0≤R) (hH : 0≤H)
    (hpoint : ∀ j, a j≤(m j)^(1/p)+R)
    (henergy : ∑ j, w j*m j ≤ H^p) :
    (∑ j, w j*(a j)^p)^(1/p) ≤ H+R*(∑ j, w j)^(1/p) := by
  have hp0 : 0<p := by linarith
  have hp' : 0≤1/p := by positivity
  let f (j : J) := (w j)^(1/p)*(m j)^(1/p)
  let g (j : J) := (w j)^(1/p)*R
  have hf (j : J) : 0≤f j := by unfold f; exact mul_nonneg (Real.rpow_nonneg (hw j) _) (Real.rpow_nonneg (hm j) _)
  have hg (j : J) : 0≤g j := by unfold g; exact mul_nonneg (Real.rpow_nonneg (hw j) _) hR
  have he (j : J) : (f j)^p = w j*m j := by
    unfold f
    rw [Real.mul_rpow (Real.rpow_nonneg (hw j) _) (Real.rpow_nonneg (hm j) _),
      ← Real.rpow_mul (hw j), ← Real.rpow_mul (hm j), one_div_mul_cancel hp0.ne',
      Real.rpow_one, Real.rpow_one]
  have he' (j : J) : (g j)^p = w j*R^p := by
    unfold g
    rw [Real.mul_rpow (Real.rpow_nonneg (hw j) _) hR, ← Real.rpow_mul (hw j),
      one_div_mul_cancel hp0.ne', Real.rpow_one]
  calc
    _ ≤ (∑ j, (f j+g j)^p)^(1/p) := by
      apply Real.rpow_le_rpow (Finset.sum_nonneg fun j _ => mul_nonneg (hw j) (Real.rpow_nonneg (ha j) _)) _ hp'
      apply Finset.sum_le_sum
      intro j hj
      have H := mul_le_mul_of_nonneg_left (hpoint j) (Real.rpow_nonneg (hw j) (1/p))
      unfold f g
      rw [mul_add] at H
      have H' := Real.rpow_le_rpow (mul_nonneg (Real.rpow_nonneg (hw j) _) (ha j)) H hp0.le
      rw [Real.mul_rpow (Real.rpow_nonneg (hw j) _) (ha j), ← Real.rpow_mul (hw j),
        one_div_mul_cancel hp0.ne', Real.rpow_one] at H'
      exact H'
    _ ≤ (∑ j, (f j)^p)^(1/p)+(∑ j, (g j)^p)^(1/p) :=
      Real.Lp_add_le_of_nonneg Finset.univ hp (fun j _ => hf j) (fun j _ => hg j)
    _ ≤ _ := by
      simp_rw [he,he']
      apply add_le_add
      · have hh := Real.rpow_le_rpow (Finset.sum_nonneg fun j _ => mul_nonneg (hw j) (hm j)) henergy hp'
        rw [← Real.rpow_mul hH, mul_one_div_cancel hp0.ne', Real.rpow_one] at hh
        exact hh
      · rw [← Finset.sum_mul, Real.mul_rpow (Finset.sum_nonneg fun j _ => hw j) (Real.rpow_nonneg hR _),
          ← Real.rpow_mul hR, mul_one_div_cancel hp0.ne', Real.rpow_one, mul_comm]

end FarmerJohnson.BoxMinkowski
#print axioms FarmerJohnson.BoxMinkowski.weighted_root_bound
