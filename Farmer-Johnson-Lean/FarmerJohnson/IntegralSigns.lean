import FarmerJohnson.RademacherCube
import Mathlib.Tactic

open scoped BigOperators
namespace FarmerJohnson.IntegralSigns
open Rademacher
noncomputable section

theorem sign_abs (b : Bool) : |sign b| = 1 := by cases b <;> norm_num [sign]
theorem sign_not (b : Bool) : sign (!b) = -sign b := by cases b <;> norm_num [sign]

def flip {S : Type*} [DecidableEq S] (x : S) : (S → Bool) ≃ (S → Bool) where
  toFun v i := if i=x then !v i else v i
  invFun v i := if i=x then !v i else v i
  left_inv := by intro v; funext i; by_cases hi : i=x <;> simp [hi]
  right_inv := by intro v; funext i; by_cases hi : i=x <;> simp [hi]

theorem flip_at {S : Type*} [DecidableEq S] (x : S) (v : S → Bool) :
    flip x v x = !v x := by simp [flip]
theorem flip_other {S : Type*} [DecidableEq S] {x y : S} (h : y ≠ x) (v : S → Bool) :
    flip x v y = v y := by simp [flip,h]

theorem abs_sign_diff_sum {S : Type*} [Fintype S] [DecidableEq S] {x y : S}
    (hne : x ≠ y) :
    (∑ v : S → Bool, |sign (v x)-sign (v y)|) = Fintype.card (S → Bool) := by
  let f : (S → Bool) → ℝ := fun v => |sign (v x)-sign (v y)|
  have he : (∑ v : S → Bool, f (flip x v)) = ∑ v, f v := Equiv.sum_comp (flip x) f
  have hp (v : S → Bool) : f v + f (flip x v) = 2 := by
    unfold f
    rw [flip_at, flip_other (Ne.symm hne)]
    cases hx : v x <;> cases hy : v y <;> norm_num [sign,hx,hy]
  have hs : (∑ v, f v) + (∑ v, f (flip x v)) = (Fintype.card (S → Bool):ℝ)*2 := by
    rw [← Finset.sum_add_distrib]
    simp [hp]
  rw [he] at hs
  change ∑ v, f v = _
  linarith

theorem signedSum_sub {n : ℕ} (a b : Fin n → ℝ) (r : Fin n → Bool) :
    signedSum a r - signedSum b r = signedSum (fun i => a i-b i) r := by
  unfold signedSum
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  ring

theorem signedSum_difference_le {n : ℕ} (a b : Fin n → ℝ) (r : Fin n → Bool) :
    |signedSum a r-signedSum b r| ≤ ∑ i, |a i-b i| := by
  rw [signedSum_sub]
  unfold signedSum
  calc
    _ ≤ ∑ i, |sign (r i) * (a i-b i)| := Finset.abs_sum_le_sum_abs _ _
    _ = _ := by simp [abs_mul,sign_abs]

end
end FarmerJohnson.IntegralSigns

#print axioms FarmerJohnson.IntegralSigns.sign_abs
#print axioms FarmerJohnson.IntegralSigns.sign_not
#print axioms FarmerJohnson.IntegralSigns.flip_at
#print axioms FarmerJohnson.IntegralSigns.flip_other
#print axioms FarmerJohnson.IntegralSigns.abs_sign_diff_sum
#print axioms FarmerJohnson.IntegralSigns.signedSum_sub
#print axioms FarmerJohnson.IntegralSigns.signedSum_difference_le
