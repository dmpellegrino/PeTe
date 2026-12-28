import FarmerJohnson.CKCompactGlue

/-! The C(K) gluing lemma with all cutoff and coordinate-existence
hypotheses discharged, including the compact-image refinement. -/
open scoped ContDiff
open Filter Topology
namespace FarmerJohnson.CK
noncomputable section

variable {K : Type*} [TopologicalSpace K] [CompactSpace K] [T2Space K] [Infinite K]
variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]

omit [TopologicalSpace K] [CompactSpace K] [T2Space K] in
/-- Every finite set of distinct evaluation points can be chosen
away from a specified t*. -/
theorem exists_points_off (t : K) (n : ℕ → ℕ) :
    ∃ s : ∀ j, Fin (n j) ↪ K, ∀ j i, s j i ≠ t := by
  classical
  let A : Set K := ({t} : Set K)ᶜ
  letI : Infinite A := (Set.finite_singleton t).infinite_compl.to_subtype
  let e := Infinite.natEmbedding A
  let s (j : ℕ) : Fin (n j) ↪ K :=
    (⟨fun i => (e i.val).val,Subtype.val_injective.comp (e.injective.comp Fin.val_injective)⟩)
  exact ⟨s,fun j i => (e i.val).property⟩

/-- Exact global smooth C(K) gluing lemma from a sequence of bounded
C∞ contractions H_j. All cutoffs and charts are actual constructions.
If the block ranges are relatively compact and their uniform norm
bounds tend to zero, the same F has relatively compact range. -/
theorem ck_glue_full (t : K) (n : ℕ → ℕ) (b : ℕ → NNReal)
    (H : ∀ j, (Fin (n j) → ℝ) → Y) (M : ℕ → ℝ)
    (hb : ∀ j, 1 < b j) (hH : ∀ j, ContDiff ℝ ∞ (H j))
    (hHLip : ∀ j, LipschitzWith 1 (H j)) (hbound : ∀ j z, ‖H j z‖ ≤ M j) :
    ∃ F : C(K,ℝ) → Y, ContDiff ℝ ∞ F ∧ LipschitzWith 1 F ∧ F 0 = 0 ∧
      (∀ j, ∃ A : (Fin (n j) → ℝ) →ₗ[ℝ] C(K,ℝ), ∃ f₀ : C(K,ℝ),
        Isometry (fun z => f₀ + A z) ∧
        ∀ z, F (f₀ + A ((b j:ℝ) • z)) = H j z) ∧
      ((∀ j, IsCompact (closure (Set.range (H j)))) → Tendsto M atTop (𝓝 0) →
        IsCompact (closure (Set.range F))) := by
  obtain ⟨s,hs⟩ := exists_points_off t n
  have hM : ∀ j, 0 ≤ M j := fun j => (norm_nonneg (H j 0)).trans (hbound j 0)
  obtain ⟨θ,c,L,hθ,hLip,hunit,hone,hzero,hbudget,hloc,hdis⟩ :=
    exists_placed_cutoffs b M hb hM
  have hb0 : ∀ j, b j ≠ 0 := fun j => ne_of_gt (zero_lt_one.trans (hb j))
  exact ⟨ckGlueMap t n s b θ H,
    ckGlueMap_smooth t n s b θ H hloc hdis hθ hH,
    ckGlueMap_contraction t n s b θ H L M hloc hdis hθ hH hLip hHLip hunit hbound hbudget,
    ckGlueMap_zero t n s b θ H hzero,
    ckGlueMap_chart t n s b θ H hs c hb0 hdis hone,
    fun hC hlim => ckGlueMap_relativelyCompact t n s b θ H M hloc hdis hunit hC hbound hlim⟩

end
end FarmerJohnson.CK
#print axioms FarmerJohnson.CK.exists_points_off
#print axioms FarmerJohnson.CK.ck_glue_full
