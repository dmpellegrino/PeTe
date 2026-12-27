import LPChunks.LewisRows

namespace PTLewis
open scoped RealInnerProductSpace

variable {I V E : Type*} [Fintype I] [AddCommGroup V] [Module ℝ V]
  [FiniteDimensional ℝ V] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

noncomputable def normalizedCopies (b : I → E) (k : I → ℕ) (p B : ℝ)
    (i : I) : E := B^(-1/p) • ((k i : ℝ)^(-1/p) • b i)

theorem normalized_copies_moment (b : I → E) (k : I → ℕ) (p B : ℝ)
    (hp : 0 < p) (hB : 0 < B) (hk : ∀ i, 0 < k i) (y : E) :
    (∑ i, ∑ _j : Fin (k i), |⟪normalizedCopies b k p B i,y⟫|^p) =
      B⁻¹ * ∑ i, |⟪b i,y⟫|^p := by
  rw [← split_family_moment p (fun i => ⟪b i,y⟫) k hp hk, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [normalizedCopies,real_inner_smul_left,real_inner_smul_left,abs_mul,
    abs_of_nonneg (Real.rpow_nonneg hB.le _),Real.mul_rpow (by positivity) (abs_nonneg _),
    ← Real.rpow_mul hB.le,div_mul_cancel₀ _ hp.ne',Real.rpow_neg_one]

omit [Fintype I] in
theorem normalized_copies_norm (b : I → E) (k : I → ℕ) (p B : ℝ)
    (hp : 0 < p) (hB : 0 < B) (hk : ∀ i, 0 < k i)
    (h : ∀ i, ‖b i‖^p ≤ (k i : ℝ)*B) (i : I) :
    ‖normalizedCopies b k p B i‖ ≤ 1 := by
  have hi : 0 < (k i : ℝ) := by exact_mod_cast hk i
  apply (Real.rpow_le_rpow_iff (norm_nonneg _) zero_le_one hp).mp
  rw [Real.one_rpow,normalizedCopies,norm_smul,norm_smul,
    Real.norm_of_nonneg (Real.rpow_nonneg hB.le _),
    Real.norm_of_nonneg (Real.rpow_nonneg hi.le _),
    Real.mul_rpow (by positivity) (by positivity),
    Real.mul_rpow (by positivity : 0 ≤ (k i : ℝ)^(-1/p)) (norm_nonneg _),
    ← Real.rpow_mul hB.le,← Real.rpow_mul hi.le,div_mul_cancel₀ _ hp.ne',
    Real.rpow_neg_one,Real.rpow_neg_one,inv_mul_eq_div,inv_mul_eq_div,
    div_le_iff₀ hB,one_mul,div_le_iff₀ hi,mul_comm B]
  exact h i

/-- The normalized family in Section 2, indexed by the original labels
and their copy numbers. Its level W uses the original cardinality. -/
theorem lewis_split_normalization (a : I → V →ₗ[ℝ] ℝ) (p : ℝ)
    (hp : 2 < p) (hr : 0 < rowRank a) (hn : 0 < Fintype.card I) :
    let N := (Fintype.card I : ℝ)
    let r := (rowRank a : ℝ)
    ∃ (b : I → EuclideanSpace ℝ (Fin (rowRank a))) (k : I → ℕ) (B : ℝ),
      0 < B ∧ (∀ i, 0 < k i) ∧
      N ≤ (∑ i, (k i : ℝ)) ∧ (∑ i, (k i : ℝ)) ≤ 9*N/8 ∧
      (∀ x : V, ∃ y, ∀ i, a i x = ⟪b i,y⟫) ∧
      (∀ i, ‖normalizedCopies b k p B i‖ ≤ 1) ∧
      ∀ y, (∑ i, ∑ _j : Fin (k i), |⟪normalizedCopies b k p B i,y⟫|^p)
        ≤ N/(8*r^(p/2)) → ‖y‖ ≤ 1 := by
  intro N r
  obtain ⟨b,hb,hrep,hball⟩ := lewis_rows a p hp hr
  have hN : 0 < N := Nat.cast_pos.mpr hn
  have hR : 0 < r := Nat.cast_pos.mpr hr
  let A := ∑ i, ‖b i‖^p
  have hA : 0 < A := hb
  let B := 8*A/N
  have hB : 0 < B := by unfold B; positivity
  have hp0 : 0 < p := by linarith
  obtain ⟨k,hk,hsmall,hlo,hhi⟩ := split_choose_family (fun i => ‖b i‖^p) B
    (fun _ => Real.rpow_nonneg (norm_nonneg _) _) hB
  refine ⟨b,k,B,hB,hk,hlo,split_nine_eighths N _ A hN hA hhi,hrep,
    normalized_copies_norm b k p B hp0 hB hk hsmall,?_⟩
  intro y hy
  rw [normalized_copies_moment b k p B hp0 hB hk,inv_mul_eq_div,div_le_iff₀ hB] at hy
  apply hball
  have he : N/(8*r^(p/2))*B = A/r^(p/2) := by
    unfold B
    field_simp
    ring
  rw [he] at hy
  exact hy

#print axioms normalized_copies_moment
#print axioms normalized_copies_norm
#print axioms lewis_split_normalization
end PTLewis

