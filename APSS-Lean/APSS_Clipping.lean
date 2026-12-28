module
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Algebra.Order.Group.MinMax
public section
namespace APSS

theorem clipped_power_lipschitz (q t z w : ℝ) (hq : 1 ≤ q) (ht : 0 ≤ t) :
    |min (|z|^q) (t^q) - min (|w|^q) (t^q)| ≤ q*t^(q-1)*|z-w| := by
  have hq0 : 0 ≤ q := by linarith
  have hq1 : 0 ≤ q-1 := by linarith
  have hrep (x : ℝ) : min (|x|^q) (t^q) = (min |x| t)^q := by
    rcases le_total |x| t with h|h
    · rw [min_eq_left h, min_eq_left (Real.rpow_le_rpow (abs_nonneg _) h hq0)]
    · rw [min_eq_right h, min_eq_right (Real.rpow_le_rpow ht h hq0)]
  have hm (x : ℝ) : min |x| t ∈ Set.Icc (0:ℝ) t :=
    ⟨le_min (abs_nonneg _) ht, min_le_right _ _⟩
  have hM := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun x : ℝ => x^q) (f' := fun x : ℝ => q*x^(q-1))
    (s := Set.Icc (0:ℝ) t)
    (fun x _ => (Real.hasDerivAt_rpow_const (Or.inr hq)).hasDerivWithinAt)
    (fun x hx => by
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hq0 (Real.rpow_nonneg hx.1 _))]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hx.1 hx.2 hq1) hq0)
    (convex_Icc 0 t) (hm w) (hm z)
  simp only [Real.norm_eq_abs] at hM
  rw [hrep, hrep]
  refine hM.trans (mul_le_mul_of_nonneg_left ?_ (mul_nonneg hq0 (Real.rpow_nonneg ht _)))
  have hmin := abs_min_sub_min_le_max |z| t |w| t
  simp only [sub_self, abs_zero, max_eq_left (abs_nonneg (|z| - |w|))] at hmin
  exact hmin.trans (abs_abs_sub_abs_le_abs_sub _ _)
#print axioms clipped_power_lipschitz
end APSS
