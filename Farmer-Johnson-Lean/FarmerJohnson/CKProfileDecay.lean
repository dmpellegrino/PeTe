import FarmerJohnson.CKFiniteCriterion
open Filter Topology
namespace FarmerJohnson.CK
noncomputable section

theorem choose_two_lower {n k : ℕ} (hk : 2 ≤ k) (hk' : k+2 ≤ n) :
    (n:ℝ)^2 ≤ 4*(n.choose k:ℝ) := by
  have aux (j : ℕ) (hj : 2 ≤ j) (hj' : j ≤ n/2) : n.choose 2 ≤ n.choose j := by
    induction j, hj using Nat.le_induction with
    | base => exact le_rfl
    | succ j hj ih =>
      exact (ih (by omega)).trans (Nat.choose_le_succ_of_lt_half_left (by omega))
  have H : n.choose 2 ≤ n.choose k := by
    by_cases h : k ≤ n/2
    · exact aux k hk h
    · rw [← Nat.choose_symm (show k≤n by omega)]
      exact aux _ (by omega) (by omega)
  have hnn : (n:ℝ) ≥ 4 := by exact_mod_cast (show n≥4 by omega)
  have hl : n*(n-1) ≤ 2*n.choose k+1 := by rw [Nat.choose_two_right] at H; omega
  have hl' : (n:ℝ)*((n:ℝ)-1) ≤ 2*(n.choose k:ℝ)+1 := by
    have H' : (n:ℝ)*((n-1:ℕ):ℝ) ≤ 2*(n.choose k:ℝ)+1 := by exact_mod_cast hl
    rwa [Nat.cast_sub (by omega : 1≤n),Nat.cast_one] at H'
  nlinarith

theorem sum_profile_decay (n : ℕ) (hn : 4≤n) (f : ℕ → ℝ)
    (h1 : f 1 ≤ 1/(n:ℝ))
    (h : ∀ k, 2≤k → k+2≤n → f k ≤ 1/(n.choose k:ℝ)) :
    f 1 + ∑ k ∈ Finset.Icc 2 (n-2), f k ≤ 5/(n:ℝ) := by
  have hp : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  have H : ∑ k ∈ Finset.Icc 2 (n-2), f k ≤ (n:ℝ)*(4/(n:ℝ)^2) := by
    calc
      _ ≤ ∑ _k ∈ Finset.Icc 2 (n-2), 4/(n:ℝ)^2 := by
        apply Finset.sum_le_sum
        intro k hk
        obtain ⟨ha,hb⟩ := Finset.mem_Icc.mp hk
        have hc : k+2≤n := by omega
        have hx : (0:ℝ)<n.choose k := by exact_mod_cast Nat.choose_pos (show k≤n by omega)
        exact (h k ha hc).trans ((div_le_div_iff₀ hx (by positivity)).mpr (by
          simpa using choose_two_lower ha hc))
      _ ≤ _ := by
        rw [Finset.sum_const,nsmul_eq_mul]
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact_mod_cast (show (Finset.Icc 2 (n-2)).card ≤ n by rw [Nat.card_Icc]; omega)
  calc
    _ ≤ 1/(n:ℝ) + (n:ℝ)*(4/(n:ℝ)^2) := add_le_add h1 H
    _ = _ := by field_simp; ring
end
end FarmerJohnson.CK
#print axioms FarmerJohnson.CK.choose_two_lower
#print axioms FarmerJohnson.CK.sum_profile_decay
