import FarmerJohnson.CKAffineChart
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! The cutoff-product estimate in the C(K) gluing argument. A
pointwise finite block has the desired contraction constant even
without differentiating it; when the factors are smooth the block
is genuinely Fréchet smooth. -/
open scoped BigOperators ContDiff
namespace FarmerJohnson.CK
noncomputable section
variable {A : Type*} [PseudoMetricSpace A]
variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- Sharp cutoff product estimate used with C=1/b and
L M ≤ 1-1/b. It is the metric counterpart of the product rule. -/
theorem cutoff_product_dist_le (θ : A → ℝ) (H : A → Y)
    (L C : NNReal) (M : ℝ)
    (hθ : LipschitzWith L θ) (hH : LipschitzWith C H)
    (hθunit : ∀ x, 0 ≤ θ x ∧ θ x ≤ 1) (hbound : ∀ x, ‖H x‖ ≤ M)
    (x y : A) :
    dist (θ x • H x) (θ y • H y) ≤ ((L:ℝ)*M+(C:ℝ))*dist x y := by
  have hdecomp : θ x • H x - θ y • H y =
      (θ x - θ y) • H x + θ y • (H x-H y) := by
    rw [sub_smul,smul_sub]
    abel
  have hθxy : |θ x-θ y| ≤ (L:ℝ)*dist x y := by
    simpa only [Real.dist_eq] using hθ.dist_le_mul x y
  have hHxy : ‖H x-H y‖ ≤ (C:ℝ)*dist x y := by
    rw [← dist_eq_norm]
    exact hH.dist_le_mul x y
  rw [dist_eq_norm,hdecomp]
  calc
    _ ≤ ‖(θ x-θ y) • H x‖ + ‖θ y • (H x-H y)‖ := norm_add_le _ _
    _ = |θ x-θ y| * ‖H x‖ + θ y * ‖H x-H y‖ := by
      rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (hθunit y).1]
    _ ≤ ((L:ℝ)*dist x y)*M + 1*((C:ℝ)*dist x y) := by
      exact add_le_add (mul_le_mul hθxy (hbound x) (norm_nonneg _) (by positivity))
        (mul_le_mul (hθunit y).2 hHxy (norm_nonneg _) zero_le_one)
    _ = _ := by ring

theorem cutoff_product_contraction (θ : A → ℝ) (H : A → Y)
    (L C : NNReal) (M : ℝ)
    (hθ : LipschitzWith L θ) (hH : LipschitzWith C H)
    (hθunit : ∀ x, 0 ≤ θ x ∧ θ x ≤ 1) (hbound : ∀ x, ‖H x‖ ≤ M)
    (hbudget : (L:ℝ)*M+(C:ℝ) ≤ 1) :
    LipschitzWith 1 (fun x => θ x • H x) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [NNReal.coe_one,one_mul]
  exact (cutoff_product_dist_le θ H L C M hθ hH hθunit hbound x y).trans
    (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hbudget (dist_nonneg : 0 ≤ dist x y))

/-- Smooth cutoff products are Fréchet smooth, by the actual scalar
multiplication rule. -/
theorem cutoff_product_smooth {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (θ : E → ℝ) (H : E → Y) (hθ : ContDiff ℝ ∞ θ) (hH : ContDiff ℝ ∞ H) :
    ContDiff ℝ ∞ (fun x => θ x • H x) := hθ.smul hH

end
end FarmerJohnson.CK
#print axioms FarmerJohnson.CK.cutoff_product_dist_le
#print axioms FarmerJohnson.CK.cutoff_product_contraction
#print axioms FarmerJohnson.CK.cutoff_product_smooth
