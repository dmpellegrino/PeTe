import FarmerJohnson.CKProfileBoxes
import FarmerJohnson.CKProfileEstimate
import FarmerJohnson.CKProfileDecay
namespace FarmerJohnson.CK
noncomputable section
variable {n : ℕ}

def profileTerm (h : ℝ) (p : LiftProfile n) : ℝ :=
  (∏ i : Fin 4, n.choose (p i).2.val * (p i).2.val.choose (p i).1.val : ℕ) *
    (if ProfileCondition h p then profileWeight p else 0)

theorem profileTerm_nonneg (h : ℝ) (p : LiftProfile n) : 0 ≤ profileTerm h p := by
  unfold profileTerm profileWeight
  apply mul_nonneg (by positivity)
  split
  · exact Finset.prod_nonneg (fun _ _ => by positivity)
  · exact le_rfl

def boxMass (n D k : ℕ) : ℝ :=
  if 5*k ≤ 3*n then ∑ p ∈ boxProfiles n k (k/D), profileTerm (1/(4*(D:ℝ))) p else 0

theorem boxMass_le (D k : ℕ) (hk : k≤n)
    (hnum : 5*k ≤ 3*n → shortChooseSum n (k/D)^32 ≤ (n.choose k:ℝ)) :
    boxMass n D k ≤ 1/(n.choose k:ℝ) := by
  classical
  unfold boxMass
  split
  case isFalse => positivity
  case isTrue h =>
    let d := k/D
    let T := shortChooseSum n d
    let C := (n.choose k:ℝ)
    have hc : 0<C := by unfold C; exact_mod_cast Nat.choose_pos hk
    have ht : 0≤T := shortChooseSum_nonneg _ _
    have hd : d ≤ n := (Nat.div_le_self _ _).trans hk
    have hT : (d:ℝ)+1 ≤ T := by
      have H : ∑ _i ∈ Finset.range (d+1), (1:ℝ) ≤ ∑ i ∈ Finset.range (d+1), (n.choose i:ℝ) := by
        apply Finset.sum_le_sum
        intro i hi
        have hi' := Finset.mem_range.mp hi
        exact_mod_cast Nat.choose_pos (show i≤n by omega)
      simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_one,Nat.cast_add,Nat.cast_one] at H
      exact H.trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega : d+1≤2*d+1))
        (fun _ _ _ => by positivity))
    have hT1 : 1≤T := by linarith [Nat.cast_nonneg (α:=ℝ) d]
    calc
      _ ≤ ∑ _p ∈ boxProfiles n k d, T^20 / C^2 := by
        apply Finset.sum_le_sum
        intro p hp
        unfold profileTerm
        split
        · exact profile_count_weight_le_shortChoose n k d p hk ((mem_boxProfiles k d p).mp hp)
        · rw [mul_zero]; positivity
      _ = ((boxProfiles n k d).card:ℝ) * (T^20 / C^2) := by simp
      _ ≤ T^8 * (T^20 / C^2) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        have hh : ((boxProfiles n k d).card:ℝ) ≤ ((d:ℝ)+1)^8 := by exact_mod_cast boxProfiles_card n k d
        exact hh.trans (pow_le_pow_left₀ (by positivity) hT _)
      _ = T^28 / C^2 := by rw [← mul_div_assoc,← pow_add]
      _ ≤ C / C^2 := div_le_div_of_nonneg_right ((pow_le_pow_right₀ hT1 (by decide : 28≤32)).trans (hnum h)) (by positivity)
      _ = 1/C := by field_simp; ring
end
end FarmerJohnson.CK
#print axioms FarmerJohnson.CK.profileTerm_nonneg
#print axioms FarmerJohnson.CK.boxMass_le
