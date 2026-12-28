import FarmerJohnson.CKProfileEstimate
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Analysis.SpecialFunctions.Exp

/-! Binomial lower bound and short-sum generating-function upper bound
used for elementary asymptotic estimates of the K₄ lift. -/
open scoped BigOperators
namespace FarmerJohnson.CK
noncomputable section

theorem choose_ge_div_pow (n k : ℕ) (hk : k ≤ n) :
    ((n : ℝ) / k)^k ≤ (n.choose k : ℝ) := by
  induction k generalizing n with
  | zero => simp
  | succ k ih =>
    cases n with
    | zero => omega
    | succ n =>
      have hkn : k ≤ n := Nat.le_of_succ_le_succ hk
      have hsucc : ((n+1 : ℕ).choose (k+1) : ℝ) =
          ((n:ℝ)+1)/((k:ℝ)+1) * n.choose k := by
        have h := Nat.succ_mul_choose_eq n k
        have h' : ((n:ℝ)+1) * n.choose k =
            ((n+1 : ℕ).choose (k+1) : ℝ) * ((k:ℝ)+1) := by
          exact_mod_cast h
        rw [div_mul_eq_mul_div]
        exact (eq_div_iff (by positivity : (k:ℝ)+1 ≠ 0)).mpr h'.symm
      simp only [Nat.cast_succ]
      rw [pow_succ',hsucc]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      by_cases h0 : k=0
      · simp [h0]
      · apply le_trans (pow_le_pow_left₀ (by positivity) ?_ k) (ih n hkn)
        have hkpos : 0 < (k:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero h0
        have hnle : (k:ℝ) ≤ n := by exact_mod_cast hkn
        rw [div_le_div_iff₀ (by positivity) hkpos]
        nlinarith

theorem shortChooseSum_le_generating (n d : ℕ) (z : ℝ)
    (hz : 0 < z) (hz1 : z ≤ 1) (hd : 2*d ≤ n) :
    shortChooseSum n d ≤ (1+z)^n / z^(2*d) := by
  apply (le_div_iff₀ (pow_pos hz _)).mpr
  unfold shortChooseSum
  rw [Finset.sum_mul]
  calc
    _ ≤ ∑ r ∈ Finset.range (2*d+1), (n.choose r:ℝ)*z^r := by
      apply Finset.sum_le_sum
      intro r hr
      have hr' := Finset.mem_range.mp hr
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_of_le_one hz.le hz1 (by omega : r ≤ 2*d)) (by positivity)
    _ ≤ ∑ r ∈ Finset.range (n+1), (n.choose r:ℝ)*z^r :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega)) (fun _ _ _ => by positivity)
    _ = _ := by
      rw [add_comm 1 z,add_pow]
      simp [mul_comm]

theorem shortChooseSum_le_exp (n d : ℕ) (z : ℝ)
    (hz : 0 < z) (hz1 : z ≤ 1) (hd : 2*d ≤ n) :
    shortChooseSum n d ≤ Real.exp ((n:ℝ)*z) / z^(2*d) := by
  refine (shortChooseSum_le_generating n d z hz hz1 hd).trans ?_
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [Real.exp_nat_mul]
  exact pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp z]) _

theorem shortChooseSum_le_pow_three (n d : ℕ) (hd0 : 0 < d) (hd : 2*d ≤ n) :
    shortChooseSum n d ≤ (3*(n:ℝ)/(2*(d:ℝ)))^(2*d) := by
  have hnr : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hdr : 0 < (d:ℝ) := by exact_mod_cast hd0
  let z : ℝ := 2*(d:ℝ)/n
  have hz : 0 < z := by dsimp [z]; positivity
  have hz1 : z ≤ 1 := by
    dsimp [z]
    apply (div_le_iff₀ hnr).mpr
    rw [one_mul]
    exact_mod_cast (show 2*d ≤ n from hd)
  have he : (n:ℝ)*z = (2*d:ℕ) := by
    dsimp [z]
    push_cast
    field_simp
  have h3 : Real.exp 1 ≤ 3 := by
    have h := Real.abs_exp_sub_one_le (x:=(1:ℝ)) (by norm_num)
    have h' := (abs_le.mp h).2
    norm_num at h'
    linarith
  have hpow : Real.exp ((2*d:ℕ):ℝ) ≤ (3:ℝ)^(2*d) := by
    rw [← mul_one ((2*d:ℕ):ℝ),Real.exp_nat_mul]
    exact pow_le_pow_left₀ (Real.exp_pos _).le h3 _
  calc
    _ ≤ Real.exp ((n:ℝ)*z)/z^(2*d) := shortChooseSum_le_exp n d z hz hz1 hd
    _ ≤ (3:ℝ)^(2*d)/z^(2*d) := by
      rw [he]
      exact div_le_div_of_nonneg_right hpow (by positivity)
    _ = _ := by
      rw [← div_pow]
      congr 1
      dsimp [z]
      field_simp

theorem shortChooseSum_le_pow_four (n d : ℕ) (hd0 : 0 < d) (hd : 2*d ≤ n) :
    shortChooseSum n d ≤ (4*(n:ℝ)/(2*(d:ℝ)))^(2*d) := by
  refine (shortChooseSum_le_pow_three n d hd0 hd).trans ?_
  apply pow_le_pow_left₀ (by positivity)
  gcongr
  norm_num

end
end FarmerJohnson.CK
#print axioms FarmerJohnson.CK.choose_ge_div_pow
#print axioms FarmerJohnson.CK.shortChooseSum_le_generating
#print axioms FarmerJohnson.CK.shortChooseSum_le_exp

#print axioms FarmerJohnson.CK.shortChooseSum_le_pow_three
#print axioms FarmerJohnson.CK.shortChooseSum_le_pow_four
