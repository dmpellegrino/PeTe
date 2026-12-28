import FarmerJohnson.CKProfileUnion

/-! Crude but useful numerical domination of each feasible count profile:
if every source size is within d below k and every target within d
above k, the profile contribution is at most a twentieth power of a
short binomial sum divided by choose(n,k)^2. -/
open scoped BigOperators
namespace FarmerJohnson.CK
noncomputable section

def shortChooseSum (n d : ℕ) : ℝ := ∑ r ∈ Finset.range (2*d+1), (n.choose r : ℝ)

theorem shortChooseSum_nonneg (n d : ℕ) : 0 ≤ shortChooseSum n d := by
  unfold shortChooseSum
  positivity

theorem choose_le_shortChooseSum (n d r : ℕ) (hr : r ≤ 2*d) :
    (n.choose r : ℝ) ≤ shortChooseSum n d := by
  unfold shortChooseSum
  exact Finset.single_le_sum (f := fun r : ℕ => (n.choose r : ℝ))
    (fun _ _ => by positivity) (Finset.mem_range.mpr (by omega))

theorem choose_split_le (n a b : ℕ) (hab : a ≤ b) (hbn : b ≤ n) :
    n.choose b ≤ n.choose a * n.choose (b-a) := by
  calc
    _ = n.choose b * 1 := by omega
    _ ≤ n.choose b * b.choose a :=
      Nat.mul_le_mul_left _ (Nat.choose_pos hab)
    _ = n.choose a * (n-a).choose (b-a) := Nat.choose_mul hbn hab
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.choose_le_choose _ (Nat.sub_le _ _))

theorem choose_neighbor_le (n d k b : ℕ) (hkb : k ≤ b) (hbd : b ≤ k+d) (hbn : b ≤ n) :
    (n.choose b : ℝ) ≤ (n.choose k : ℝ) * shortChooseSum n d := by
  have hsplit : (n.choose b : ℝ) ≤ (n.choose k : ℝ) * n.choose (b-k) := by
    exact_mod_cast choose_split_le n k b hkb hbn
  exact hsplit.trans (mul_le_mul_of_nonneg_left
    (choose_le_shortChooseSum n d (b-k) (by omega)) (by positivity))

theorem choose_local_le (n d k a b : ℕ) (hak : a ≤ k) (hka : k-d ≤ a)
    (hkb : k ≤ b) (hbk : b ≤ k+d) (hbn : b ≤ n) :
    (b.choose a : ℝ) ≤ shortChooseSum n d := by
  have hab := hak.trans hkb
  rw [← Nat.choose_symm hab]
  exact (show (b.choose (b-a) : ℝ) ≤ n.choose (b-a) from by
    exact_mod_cast Nat.choose_le_choose (b-a) hbn).trans
      (choose_le_shortChooseSum n d (b-a) (by omega))

theorem choose_local_ratio_le (n d k a b : ℕ) (hak : a ≤ k) (hka : k-d ≤ a)
    (hkb : k ≤ b) (hbk : b ≤ k+d) (hbn : b ≤ n) :
    (b.choose a : ℝ) / n.choose a ≤ shortChooseSum n d ^ 2 / n.choose k := by
  have hkn := hkb.trans hbn
  have han := hak.trans hkn
  have hc : 0 < (n.choose k : ℝ) := by exact_mod_cast Nat.choose_pos hkn
  have ha : 0 < (n.choose a : ℝ) := by exact_mod_cast Nat.choose_pos han
  have hnum := choose_local_le n d k a b hak hka hkb hbk hbn
  have hden := choose_neighbor_le n d a k hak (by omega) hkn
  have hT := shortChooseSum_nonneg n d
  rw [div_le_div_iff₀ ha hc]
  calc
    _ ≤ shortChooseSum n d * (n.choose k : ℝ) := mul_le_mul_of_nonneg_right hnum hc.le
    _ ≤ shortChooseSum n d * ((n.choose a : ℝ) * shortChooseSum n d) :=
      mul_le_mul_of_nonneg_left hden hT
    _ = _ := by ring

theorem profile_count_weight_le_shortChoose (n k d : ℕ) (p : LiftProfile n)
    (hkn : k ≤ n)
    (h : ∀ i : Fin 4, k-d ≤ (p i).1.val ∧ (p i).1.val ≤ k ∧
      k ≤ (p i).2.val ∧ (p i).2.val ≤ k+d) :
    (∏ i : Fin 4, n.choose (p i).2.val * (p i).2.val.choose (p i).1.val : ℕ) *
      profileWeight p ≤ shortChooseSum n d ^ 20 / (n.choose k : ℝ)^2 := by
  let T := shortChooseSum n d
  let C : ℝ := n.choose k
  have hT : 0 ≤ T := shortChooseSum_nonneg n d
  have hC : 0 < C := by dsimp [C]; exact_mod_cast Nat.choose_pos hkn
  have hb (i : Fin 4) : (p i).2.val ≤ n := Nat.le_of_lt_succ (p i).2.isLt
  have hcount : (∏ i : Fin 4, (n.choose (p i).2.val : ℝ) *
      ((p i).2.val.choose (p i).1.val : ℝ)) ≤ (C*T*T)^4 := by
    calc
      _ ≤ ∏ _i : Fin 4, C*T*T := by
        apply Finset.prod_le_prod (fun _ _ => by positivity)
        intro i _
        exact mul_le_mul
          (choose_neighbor_le n d k _ (h i).2.2.1 (h i).2.2.2 (hb i))
          (choose_local_le n d k _ _ (h i).2.1 (h i).1 (h i).2.2.1 (h i).2.2.2 (hb i))
          (by positivity) (mul_nonneg hC.le hT)
      _ = _ := by simp [Finset.prod_const]
  have hedge (e : K4Edge) :
      (profileTarget p e).choose (profileSource p e) / (n.choose (profileSource p e) : ℝ) ≤ T^2 / C := by
    unfold profileTarget profileSource
    by_cases hf : profileForward p e
    · rw [if_pos hf,if_pos hf]
      exact choose_local_ratio_le n d k _ _ (h e.val.1).2.1 (h e.val.1).1
        (h e.val.2).2.2.1 (h e.val.2).2.2.2 (hb e.val.2)
    · rw [if_neg hf,if_neg hf]
      exact choose_local_ratio_le n d k _ _ (h e.val.2).2.1 (h e.val.2).1
        (h e.val.1).2.2.1 (h e.val.1).2.2.2 (hb e.val.1)
  have hweight : profileWeight p ≤ (T^2/C)^6 := by
    unfold profileWeight
    calc
      _ ≤ ∏ _e : K4Edge, T^2/C := Finset.prod_le_prod (fun _ _ => by positivity) (fun e _ => hedge e)
      _ = _ := by rw [Finset.prod_const,Finset.card_univ,k4_edge_card]
  have hw : 0 ≤ profileWeight p := by unfold profileWeight; positivity
  push_cast
  calc
    _ ≤ (C*T*T)^4 * (T^2/C)^6 :=
      mul_le_mul hcount hweight hw (by positivity)
    _ = _ := by
      change (C*T*T)^4 * (T^2/C)^6 = T^20/C^2
      field_simp
      ring

end
end FarmerJohnson.CK
#print axioms FarmerJohnson.CK.shortChooseSum_nonneg
#print axioms FarmerJohnson.CK.choose_le_shortChooseSum
#print axioms FarmerJohnson.CK.choose_split_le
#print axioms FarmerJohnson.CK.choose_neighbor_le
#print axioms FarmerJohnson.CK.choose_local_le
#print axioms FarmerJohnson.CK.choose_local_ratio_le
#print axioms FarmerJohnson.CK.profile_count_weight_le_shortChoose
