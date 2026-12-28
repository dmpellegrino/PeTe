import FarmerJohnson.CKTreeHelly
import Mathlib.Tactic

/-! A nonnegative weighted sum of pairwise compatible binary cuts
satisfies the four-point inequality.  Compatibility excludes a pair
of cuts for which all four intersections are nonempty. -/
open scoped BigOperators
namespace FarmerJohnson.CK
noncomputable section
variable {V I : Type*}

def cutDistance (f : V → Bool) (x y : V) : ℝ := if f x = f y then 0 else 1

def CompatibleCuts (f g : V → Bool) : Prop :=
  ¬ ∃ x00 x01 x10 x11 : V,
      (f x00 = false ∧ g x00 = false) ∧
      (f x01 = false ∧ g x01 = true) ∧
      (f x10 = true ∧ g x10 = false) ∧
      (f x11 = true ∧ g x11 = true)

theorem cut_pair_strict (f : V → Bool) (x y z w : V)
    (h : cutDistance f x z + cutDistance f y w <
      cutDistance f x y + cutDistance f z w) :
    f x = f z ∧ f y = f w ∧ f x ≠ f y := by
  cases hx : f x <;> cases hy : f y <;> cases hz : f z <;> cases hw : f w <;>
    simp_all [cutDistance] <;> norm_num at *

theorem cuts_incompatible_of_strict (f g : V → Bool) (x y z w : V)
    (hf : cutDistance f x z + cutDistance f y w <
      cutDistance f x y + cutDistance f z w)
    (hg : cutDistance g x w + cutDistance g y z <
      cutDistance g x y + cutDistance g z w) :
    ¬ CompatibleCuts f g := by
  have F := cut_pair_strict f x y z w hf
  have G := cut_pair_strict g x y w z (by simpa [cutDistance,eq_comm] using hg)
  intro H
  apply H
  rcases F with ⟨hfxz,hfyw,hfxy⟩
  rcases G with ⟨hgxw,hgyz,hgxy⟩
  cases hx : f x <;> cases hy : f y <;> cases hxg : g x <;> cases hyg : g y <;>
    simp_all
  · exact ⟨⟨x,by simp_all⟩,⟨z,by simp_all⟩,⟨w,by simp_all⟩,⟨y,by simp_all⟩⟩
  · exact ⟨⟨z,by simp_all⟩,⟨x,by simp_all⟩,⟨y,by simp_all⟩,⟨w,by simp_all⟩⟩
  · exact ⟨⟨w,by simp_all⟩,⟨y,by simp_all⟩,⟨x,by simp_all⟩,⟨z,by simp_all⟩⟩
  · exact ⟨⟨y,by simp_all⟩,⟨w,by simp_all⟩,⟨z,by simp_all⟩,⟨x,by simp_all⟩⟩

def weightedCutDistance [Fintype I] (f : I → V → Bool) (a : I → ℝ) (x y : V) : ℝ :=
  ∑ i, a i * cutDistance (f i) x y

theorem weighted_compatible_cut_fourPoint [Fintype I]
    (f : I → V → Bool) (a : I → ℝ) (ha : ∀ i, 0 ≤ a i)
    (hcompat : ∀ i j, CompatibleCuts (f i) (f j)) (x y z w : V) :
    weightedCutDistance f a x y + weightedCutDistance f a z w ≤
      max (weightedCutDistance f a x z + weightedCutDistance f a y w)
        (weightedCutDistance f a x w + weightedCutDistance f a y z) := by
  classical
  let A (i : I) := cutDistance (f i) x y+cutDistance (f i) z w
  let B (i : I) := cutDistance (f i) x z+cutDistance (f i) y w
  let C (i : I) := cutDistance (f i) x w+cutDistance (f i) y z
  have H : (∀ i, A i ≤ B i) ∨ (∀ i, A i ≤ C i) := by
    by_cases h : ∀ i, A i ≤ B i
    · exact Or.inl h
    · push_neg at h
      obtain ⟨i,hi⟩ := h
      refine Or.inr (fun j => le_of_not_gt fun hj => ?_)
      exact cuts_incompatible_of_strict (f i) (f j) x y z w hi hj (hcompat i j)
  unfold weightedCutDistance
  rw [← Finset.sum_add_distrib,← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  rcases H with hB|hC
  · apply le_max_of_le_left
    exact Finset.sum_le_sum (fun i _ => by
      rw [← mul_add,← mul_add]
      exact mul_le_mul_of_nonneg_left (hB i) (ha i))
  · apply le_max_of_le_right
    exact Finset.sum_le_sum (fun i _ => by
      rw [← mul_add,← mul_add]
      exact mul_le_mul_of_nonneg_left (hC i) (ha i))

end
end FarmerJohnson.CK
#print axioms FarmerJohnson.CK.cut_pair_strict
#print axioms FarmerJohnson.CK.cuts_incompatible_of_strict
#print axioms FarmerJohnson.CK.weighted_compatible_cut_fourPoint
