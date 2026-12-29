import UpperRatioD
namespace TypicalBH
open Real

theorem oneD {m : ℕ} (hm : 0 < m) (a : VecD m 1) (ha : a ≠ 0) :
    realRatioD a = 1 := by
  have hc : Fintype.card ↥(full m 1) = 1 := by
    rw [Fintype.card_coe, full_card m 1 one_pos, Nat.add_sub_cancel, Nat.choose_self]
  obtain ⟨i,hi⟩ := Fintype.card_eq_one_iff.mp hc
  have hsum (f : ↥(full m 1) → ℝ) : ∑ j, f j = f i := by
    rw [Finset.sum_eq_single i]
    · intro j _ hj; exact (hj (hi j)).elim
    · simp
  have hn : a i ≠ 0 := by
    intro hz
    apply ha
    ext j
    rw [hi j]
    exact hz
  let z : CubeD 1 := fun _ => ⟨1, by norm_num⟩
  have hsup : realSupD a = |a i| := by
    apply le_antisymm
    · let _ : Nonempty (CubeD 1) := ⟨z⟩
      apply ciSup_le
      intro x
      unfold realPolyD
      rw [hsum, abs_mul, Finset.abs_prod]
      apply mul_le_of_le_one_right (abs_nonneg _)
      apply Finset.prod_le_one (fun _ _ => abs_nonneg _)
      intro j _
      rw [abs_pow]
      exact pow_le_one₀ (abs_nonneg _) (abs_le.mpr (x j).property)
    · have h := evalBoundD a z
      unfold realPolyD at h
      rw [hsum] at h
      simpa [z] using h
  let q := 2*(m:ℝ)/(m+1)
  have hq : 0 < q := by unfold q; positivity
  change (∑ j, |a j|^q)^(1/q) / realSupD a = 1
  rw [hsum, hsup, ← Real.rpow_mul (abs_nonneg _), one_div, mul_inv_cancel₀ hq.ne',
    Real.rpow_one, div_self (abs_ne_zero.mpr hn)]

#print axioms oneD
end TypicalBH
