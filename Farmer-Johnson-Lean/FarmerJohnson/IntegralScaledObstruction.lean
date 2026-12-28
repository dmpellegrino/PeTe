import FarmerJohnson.IntegralCZeroBlocks

/-! Simultaneous scaling of source and target preserves extension constants
when finite blocks are inserted into the c₀ and ℓ₂ sums. -/
open scoped NNReal ENNReal
namespace FarmerJohnson.IntegralBlock
noncomputable section

variable {E V : ℕ → Type*} [∀ j, NormedAddCommGroup (E j)]
  [∀ j, NormedSpace ℝ (E j)] [∀ j, NormedAddCommGroup (V j)]
  [∀ j, NormedSpace ℝ (V j)]

theorem scaled_block_extension {S : Type*} (j : ℕ) (t : ℝ) (ht : 0 < t)
    (e : S → E j) (f : S → V j)
    (A : Set (cZeroBlocks (E := E))) (T : A → lp V 2)
    (hm : ∀ a : S, cZeroInsert j (t • e a) ∈ A)
    (hT : ∀ a : S, T ⟨cZeroInsert j (t • e a), hm a⟩ j = t • f a)
    (F : cZeroBlocks (E := E) → lp V 2) (L : ℝ≥0) (hF : LipschitzWith L F)
    (hext : ∀ a : A, F a = T a) :
    ∃ G : E j → V j, LipschitzWith L G ∧ ∀ a : S, G (e a) = f a := by
  let G : E j → V j := fun x => t⁻¹ • (F (cZeroInsert j (t • x))) j
  refine ⟨G, ?_, ?_⟩
  · apply LipschitzWith.of_dist_le_mul
    intro x y
    change dist (t⁻¹ • (F (cZeroInsert j (t • x))) j)
      (t⁻¹ • (F (cZeroInsert j (t • y))) j) ≤ (L:ℝ) * dist x y
    rw [dist_smul₀, Real.norm_of_nonneg (inv_nonneg.mpr ht.le)]
    have hproj := (lpTwo_proj_contraction (E:=V) j).dist_le_mul
      (F (cZeroInsert j (t • x))) (F (cZeroInsert j (t • y)))
    simp only [NNReal.coe_one, one_mul] at hproj
    calc
      _ ≤ t⁻¹ * dist (F (cZeroInsert j (t • x))) (F (cZeroInsert j (t • y))) :=
        mul_le_mul_of_nonneg_left hproj (inv_nonneg.mpr ht.le)
      _ ≤ t⁻¹ * ((L:ℝ) * dist (cZeroInsert j (t • x)) (cZeroInsert j (t • y))) :=
        mul_le_mul_of_nonneg_left (hF.dist_le_mul _ _) (inv_nonneg.mpr ht.le)
      _ = _ := by
        have h := (cZeroInsert_isometry (E:=E) j).dist_eq (t • x) (t • y)
        rw [show dist (cZeroInsert j (t • x)) (cZeroInsert j (t • y)) = dist (t • x) (t • y) from h,
          dist_smul₀, Real.norm_of_nonneg ht.le]
        field_simp [ht.ne']; ring
  · intro a
    change t⁻¹ • (F (cZeroInsert j (t • e a))) j = f a
    rw [hext ⟨cZeroInsert j (t • e a), hm a⟩, hT a, smul_smul,
      inv_mul_cancel₀ ht.ne', one_smul]

/-- Unbounded finite extension costs persist for arbitrary positive scales. -/
theorem scaled_blocks_no_extension {S : ℕ → Type*} (t : ℕ → ℝ) (ht : ∀ j, 0 < t j)
    (e : ∀ j, S j → E j) (f : ∀ j, S j → V j)
    (A : Set (cZeroBlocks (E := E))) (T : A → lp V 2)
    (hm : ∀ j a, cZeroInsert j (t j • e j a) ∈ A)
    (hT : ∀ j a, T ⟨cZeroInsert j (t j • e j a), hm j a⟩ j = t j • f j a)
    (hbad : ∀ L : ℝ≥0, ∃ j, ¬ ∃ G : E j → V j, LipschitzWith L G ∧ ∀ a, G (e j a) = f j a) :
    ¬ ∃ F : cZeroBlocks (E := E) → lp V 2, ∃ L : ℝ≥0,
      LipschitzWith L F ∧ ∀ a : A, F a = T a := by
  rintro ⟨F,L,hF,hext⟩
  obtain ⟨j,hj⟩ := hbad L
  exact hj (scaled_block_extension j (t j) (ht j) (e j) (f j) A T (hm j) (hT j) F L hF hext)

end
end FarmerJohnson.IntegralBlock
#print axioms FarmerJohnson.IntegralBlock.scaled_block_extension
#print axioms FarmerJohnson.IntegralBlock.scaled_blocks_no_extension
