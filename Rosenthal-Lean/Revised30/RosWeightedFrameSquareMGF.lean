import RosWeightedFrameVariance
open Finset
namespace RosWeighted
noncomputable section

theorem frame_sign_even_moment_sharp {k : ℕ} (u : Fin k → ℝ) (hu : ∑ i, u i^2 ≤ 1) (m : ℕ) :
    (∑ ε, RosKh.S u ε^(2*(m+1))) ≤
      (Fintype.card (Fin k → Bool):ℝ)*4^m*((m+1).factorial:ℝ) := by
  induction m with
  | zero =>
    have h := frame_sign_variance u
    unfold finiteMean at h
    have hc : 0 < (Fintype.card (Fin k → Bool):ℝ) := by exact_mod_cast Fintype.card_pos
    rw [div_eq_iff hc.ne'] at h
    simpa using h.trans_le (mul_le_mul_of_nonneg_right hu hc.le)
  | succ m ih =>
    have h := RosKh.step (m+1) u
    have h1 : 2*(2*((m+1:ℕ):ℝ)+1)*(∑ i, u i^2) ≤ 4*((m:ℝ)+2) := by
      have h' := mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ 2*(2*((m+1:ℕ):ℝ)+1))
      push_cast at h'
      push_cast
      linarith
    have h2 : 0 ≤ ∑ ε, RosKh.S u ε^(2*(m+1)) := sum_nonneg fun _ _ => (even_two_mul (m+1)).pow_nonneg _
    calc
      _ ≤ _ := h
      _ ≤ (4*((m:ℝ)+2))*(∑ ε, RosKh.S u ε^(2*(m+1))) := mul_le_mul_of_nonneg_right h1 h2
      _ ≤ (4*((m:ℝ)+2))*((Fintype.card (Fin k → Bool):ℝ)*4^m*((m+1).factorial:ℝ)) :=
        mul_le_mul_of_nonneg_left ih (by positivity)
      _ = _ := by
        rw [Nat.factorial_succ (m+1)]
        push_cast
        rw [pow_succ]
        ring

/-- The precise first moment in the exponential-square series improves the
constant from two to five quarters, allowing the threshold 4 for L². -/
theorem frame_sign_exp_square_sharp {k : ℕ} (u : Fin k → ℝ) (hu : ∑ i, u i^2 ≤ 1) :
    finiteMean (fun ε => Real.exp ((RosKh.S u ε)^2/8)) ≤ 5/4 := by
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
  let g := fun m : ℕ => (∑ ε, a ε m)/(Fintype.card (Fin k → Bool):ℝ)
  have hg : Summable g := hsum.div_const _
  have hg0 : g 0 = 1 := by simp [g,a,hc.ne']
  have hbound (m : ℕ) : g (m+1) ≤ (1/8:ℝ)*(1/2:ℝ)^m := by
    have hM := frame_sign_even_moment_sharp u hu m
    have hrew : (∑ ε, a ε (m+1)) = (∑ ε, RosKh.S u ε^(2*(m+1)))/(8^(m+1)*((m+1).factorial:ℝ)) := by
      rw [sum_div]
      apply sum_congr rfl
      intro ε hε
      dsimp [a]
      rw [div_pow,← pow_mul,div_div]
    dsimp [g]
    rw [hrew,div_div,div_le_iff₀ (by positivity)]
    refine hM.trans_eq ?_
    rw [pow_succ,show 4^m = (1/2:ℝ)^m*8^m by rw [← mul_pow]; norm_num]
    ring
  have hgeom : ‖(1/2:ℝ)‖ < 1 := by norm_num
  have hgs : Summable (fun m => g (m+1)) := (summable_nat_add_iff 1).2 hg
  have hle := tsum_le_tsum hbound hgs ((summable_geometric_of_norm_lt_one hgeom).mul_left (1/8))
  rw [tsum_mul_left,tsum_geometric_of_norm_lt_one hgeom] at hle
  change ∑' m, g m ≤ _
  have hz := hg.sum_add_tsum_nat_add 1
  simp only [sum_range_one,hg0] at hz
  rw [← hz]
  norm_num at hle ⊢
  linarith

#print axioms frame_sign_exp_square_sharp
end
end RosWeighted
