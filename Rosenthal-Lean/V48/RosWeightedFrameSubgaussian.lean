import RosKh
import RosWeightedGaussTransferMoment
import RosWeightedFiniteHoeffding
open Finset
namespace RosWeighted
noncomputable section

theorem frame_sign_even_moment {k : ℕ} (u : Fin k → ℝ) (hu : ∑ i, (u i)^2 ≤ 1) (m : ℕ) :
    (∑ ε, RosKh.S u ε^(2*m)) ≤ (Fintype.card (Fin k → Bool):ℝ)*4^m*(m.factorial:ℝ) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h := RosKh.step m u
    have h1 : 2*(2*(m:ℝ)+1)*(∑ i, (u i)^2) ≤ 4*(m+1) := by
      have h' := mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ 2*(2*(m:ℝ)+1))
      linarith
    have h2 : 0 ≤ ∑ ε, RosKh.S u ε^(2*m) := sum_nonneg fun _ _ => (even_two_mul m).pow_nonneg _
    calc
      _ ≤ _ := h
      _ ≤ (4*(m+1))*(∑ ε, RosKh.S u ε^(2*m)) := mul_le_mul_of_nonneg_right h1 h2
      _ ≤ (4*(m+1))*((Fintype.card (Fin k → Bool):ℝ)*4^m*(m.factorial:ℝ)) :=
        mul_le_mul_of_nonneg_left ih (by positivity)
      _ = _ := by simp [Nat.factorial_succ,pow_succ]; ring

theorem frame_sign_exp_square {k : ℕ} (u : Fin k → ℝ) (hu : ∑ i, (u i)^2 ≤ 1) :
    finiteMean (fun ε => Real.exp ((RosKh.S u ε)^2/8)) ≤ 2 := by
  let a : (Fin k → Bool) → ℕ → ℝ := fun ε m => ((RosKh.S u ε)^2/8)^m/(m.factorial:ℝ)
  have ha (ε : Fin k → Bool) : Summable (a ε) := Real.summable_pow_div_factorial _
  have hsum : Summable (fun m => ∑ ε, a ε m) := by
    classical
    have hs (F : Finset (Fin k → Bool)) : Summable (fun m => ∑ ε ∈ F, a ε m) := by
      induction F using Finset.induction_on with
      | empty => simpa using (summable_zero : Summable (fun _ : ℕ => (0:ℝ)))
      | insert e F he ih =>
        simp only [sum_insert he]
        exact (ha e).add ih
    exact hs univ
  have hexp (ε : Fin k → Bool) : Real.exp ((RosKh.S u ε)^2/8) = ∑' m, a ε m := by
    rw [Real.exp_eq_exp_ℝ,NormedSpace.exp_eq_tsum_div]
  unfold finiteMean
  simp_rw [hexp]
  rw [← Summable.tsum_finsetSum (fun ε _ => ha ε), ← tsum_div_const]
  have hc : 0 < (Fintype.card (Fin k → Bool):ℝ) := by exact_mod_cast Fintype.card_pos
  have hbound (m : ℕ) : (∑ ε, a ε m)/(Fintype.card (Fin k → Bool):ℝ) ≤ (1/2:ℝ)^m := by
    have hf : 0 < (m.factorial:ℝ) := by positivity
    have hM := frame_sign_even_moment u hu m
    have hrew : (∑ ε, a ε m) = (∑ ε, RosKh.S u ε^(2*m))/(8^m*(m.factorial:ℝ)) := by
      rw [sum_div]
      apply sum_congr rfl
      intro ε hε
      dsimp [a]
      rw [div_pow,← pow_mul,div_div]
    rw [hrew,div_div,div_le_iff₀ (by positivity)]
    calc
      _ ≤ _ := hM
      _ = _ := by rw [show (1/2:ℝ)^m = ((1/2:ℝ))^m by rfl]; rw [show 4^m = (1/2:ℝ)^m*8^m by rw [← mul_pow]; norm_num]; ring
  have hgeom : ‖(1/2:ℝ)‖ < 1 := by norm_num
  have hle := tsum_le_tsum hbound (hsum.div_const _) (summable_geometric_of_norm_lt_one hgeom)
  rw [tsum_geometric_of_norm_lt_one hgeom] at hle
  norm_num at hle ⊢
  exact hle

#print axioms frame_sign_even_moment
#print axioms frame_sign_exp_square
end
end RosWeighted
