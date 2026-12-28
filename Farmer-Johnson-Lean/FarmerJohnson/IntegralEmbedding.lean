import FarmerJohnson.IntegralBlockUpper
import Mathlib.Analysis.Normed.Group.Constructions

open scoped BigOperators
namespace FarmerJohnson.IntegralBlock
open Rademacher IntegralSigns
noncomputable section

def signEmbedding {d : ℕ} (x : Fin d → ℝ) : (Fin d → Bool) → ℝ :=
  fun r => signedSum x r

theorem signedSum_choose {d : ℕ} (x : Fin d → ℝ) :
    signedSum x (fun i => decide (0 ≤ x i)) = ∑ i, |x i| := by
  unfold signedSum
  apply Finset.sum_congr rfl
  intro i hi
  by_cases h : 0 ≤ x i
  · simp [sign, h, abs_of_nonneg h]
  · have hn : x i ≤ 0 := le_of_not_ge h
    simp [sign,h,abs_of_nonpos hn]

theorem signEmbedding_dist {d : ℕ} (x y : Fin d → ℝ) :
    dist (signEmbedding x) (signEmbedding y) = ∑ i, |x i-y i| := by
  rw [dist_eq_norm]
  apply le_antisymm
  · apply (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun i _ => abs_nonneg _)).2
    intro r
    change ‖signedSum x r-signedSum y r‖ ≤ _
    rw [Real.norm_eq_abs]
    exact signedSum_difference_le x y r
  · let a : Fin d → ℝ := fun i => x i-y i
    let r : Fin d → Bool := fun i => decide (0 ≤ a i)
    have h := (pi_norm_le_iff_of_nonneg (norm_nonneg (signEmbedding x-signEmbedding y))).1
      (le_refl ‖signEmbedding x-signEmbedding y‖) r
    change ‖signedSum x r-signedSum y r‖ ≤ _ at h
    rw [Real.norm_eq_abs,signedSum_sub] at h
    change |signedSum a r| ≤ _ at h
    rw [show signedSum a r = ∑ i, |a i| from signedSum_choose a,
        abs_of_nonneg (Finset.sum_nonneg fun i _ => abs_nonneg _)] at h
    exact h

theorem signEmbedding_injective (d : ℕ) : Function.Injective (@signEmbedding d) := by
  intro x y h
  have hd := signEmbedding_dist x y
  rw [h,dist_self] at hd
  funext i
  have hi : |x i-y i| ≤ ∑ j, |x j-y j| :=
    Finset.single_le_sum (f := fun j => |x j-y j|) (fun j _ => abs_nonneg _) (Finset.mem_univ i)
  rw [← hd] at hi
  exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm hi (abs_nonneg _)))

end
end FarmerJohnson.IntegralBlock

#print axioms FarmerJohnson.IntegralBlock.signedSum_choose
#print axioms FarmerJohnson.IntegralBlock.signEmbedding_dist
#print axioms FarmerJohnson.IntegralBlock.signEmbedding_injective
