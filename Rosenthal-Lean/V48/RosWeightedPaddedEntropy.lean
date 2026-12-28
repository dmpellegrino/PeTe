import RosWeightedSmallUniform
open Finset
namespace RosWeighted
noncomputable section

def paddedMesh (R B : ℝ) (j : ℕ) : ℝ :=
  if R ≤ j then B*(R/(j:ℝ))^2 else 2*B

theorem paddedMesh_pos (R B : ℝ) (hR : 0 < R) (hB : 0 < B) (j : ℕ) :
    0 < paddedMesh R B j := by
  unfold paddedMesh
  split
  · have : 0 < (j:ℝ) := by linarith
    positivity
  · positivity

theorem inactive_alphabet (B : ℝ) (hB : 0 < B) :
    roundingPairAlphabet (2*B) B = { (0,0) } := by
  have he : B/(2*B) = 1/2 := by field_simp <;> ring
  have hf : ⌊B/(2*B)⌋ = (0:ℤ) := by rw [he]; norm_num
  simp [roundingPairAlphabet,roundingAlphabet,hf]

theorem padded_entropy_card {X : Type} [Fintype X] [DecidableEq X] [Nonempty X]
    (J : Finset ℕ) (R N : ℕ) (hR : 0 < R)
    (p M B b : ℝ) (hp : 2 < p) (hM : 0 ≤ M) (hB : 0 < B)
    (l : ℕ → ℕ) (q : (i : ↥J) → X → Fin (l i.val))
    (hJ : ∀ j ∈ J, j < R*2^N)
    (hl : ∀ j ∈ Ico R (R*2^N), (l j:ℝ) ≤ M*(j:ℝ)^(1-p)) :
    ((roundedFamily (fun i : ↥J => l i.val) (fun i => paddedMesh R B i.val) B b q).card:ℝ) ≤
      Real.exp (roundingEntropyConstant p*M*(R:ℝ)^(2-p)) := by
  classical
  let f := fun j : ℕ => ((roundingPairAlphabet (paddedMesh R B j) B).card:ℝ)^(l j)
  have hf (j : ℕ) : 1 ≤ f j := by
    have hd := paddedMesh_pos R B (by exact_mod_cast hR) hB j
    have hc := (roundingAlphabet_nonempty _ _ hd hB.le).card_pos
    have hc' : 1 ≤ ((roundingAlphabet (paddedMesh R B j) B).card:ℝ) := by exact_mod_cast hc
    unfold f roundingPairAlphabet
    rw [card_product,Nat.cast_mul]
    exact one_le_pow₀ (by nlinarith : (1:ℝ) ≤ _)
  have hsub : J.filter (fun j => R ≤ j) ⊆ Ico R (R*2^N) := by
    intro j hj
    exact mem_Ico.mpr ⟨(mem_filter.mp hj).2,hJ j (mem_filter.mp hj).1⟩
  calc
    _ ≤ ∏ i : ↥J, f i.val := roundedFamily_card_le _ _ _ _ _
    _ = ∏ j ∈ J, f j := prod_coe_sort J f
    _ = ∏ j ∈ J.filter (fun j => R ≤ j), f j := by
      rw [prod_filter]
      apply prod_congr rfl
      intro j hj
      by_cases h : R ≤ j
      · simp [h]
      · have h' : ¬ (R:ℝ) ≤ j := by exact_mod_cast h
        simp [h,f,paddedMesh,h',inactive_alphabet B hB]
    _ ≤ ∏ j ∈ Ico R (R*2^N), f j :=
      by
        have he : J.filter (fun j => R ≤ j) =
          (Ico R (R*2^N)).filter (fun j => j ∈ J.filter (fun j => R ≤ j)) := by
          ext j; simp only [mem_filter]; exact ⟨fun h => ⟨hsub (mem_filter.mpr h),h⟩,And.right⟩
        rw [he,prod_filter]
        apply prod_le_prod
        · intro j hj
          split <;> linarith [hf j]
        · intro j hj
          split <;> linarith [hf j]
    _ = ∏ j ∈ Ico R (R*2^N), ((roundingPairAlphabet (B*((R:ℝ)/j)^2) B).card:ℝ)^(l j) := by
      apply prod_congr rfl
      intro j hj
      have hrj : (R:ℝ) ≤ j := by exact_mod_cast (mem_Ico.mp hj).1
      simp [f,paddedMesh,(mem_Ico.mp hj).1]
    _ ≤ _ := rounding_array_count R N hR p M B hp hM hB l hl

#print axioms padded_entropy_card
end
end RosWeighted
