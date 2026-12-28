import FarmerJohnson.CKGlueBlocks

/-! Global C(K) smooth gluing, with explicit disjoint, locally finite
scalar cutoffs satisfying the exact manuscript budget. The affine
charts recover the prescribed finite-dimensional maps. -/
open scoped BigOperators ContDiff
open Filter Topology
namespace FarmerJohnson.CK
noncomputable section
variable {K : Type*} [TopologicalSpace K] [CompactSpace K] [T2Space K]
variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
variable (t : K) (n : ℕ → ℕ) (s : ∀ j, Fin (n j) ↪ K)
variable (b : ℕ → NNReal) (θ : ℕ → ℝ → ℝ) (H : ∀ j, (Fin (n j) → ℝ) → Y)

def ckGlueMap : C(K,ℝ) → Y :=
  glueMap (fun j => ckBlock (s j) t (b j) (θ j) (H j))

omit [T2Space K] in
theorem ckGlueMap_locallyFinite (hloc : LocallyFinite (fun j => tsupport (θ j))) :
    LocallyFinite (fun j => tsupport (ckBlock (s j) t (b j) (θ j) (H j))) :=
  (hloc.preimage_continuous (pointEvaluation_lipschitz t).continuous).subset
    (fun j => ckBlock_tsupport_subset (s j) t (b j) (θ j) (H j))

omit [T2Space K] in
theorem ckGlueMap_disjoint (hdis : ∀ i j, i ≠ j → Disjoint (tsupport (θ i)) (tsupport (θ j))) :
    ∀ i j, i ≠ j →
      Disjoint (tsupport (ckBlock (s i) t (b i) (θ i) (H i)))
        (tsupport (ckBlock (s j) t (b j) (θ j) (H j))) := by
  intro i j hij
  exact ((hdis i j hij).preimage (fun f : C(K,ℝ) => f t)).mono
    (ckBlock_tsupport_subset (s i) t (b i) (θ i) (H i))
    (ckBlock_tsupport_subset (s j) t (b j) (θ j) (H j))

omit [T2Space K] in
theorem ckGlueMap_smooth (hloc : LocallyFinite (fun j => tsupport (θ j)))
    (hdis : ∀ i j, i ≠ j → Disjoint (tsupport (θ i)) (tsupport (θ j)))
    (hθ : ∀ j, ContDiff ℝ ∞ (θ j)) (hH : ∀ j, ContDiff ℝ ∞ (H j)) :
    ContDiff ℝ ∞ (ckGlueMap t n s b θ H) :=
  glueMap_smooth _ (ckGlueMap_locallyFinite t n s b θ H hloc)
    (ckGlueMap_disjoint t n s b θ H hdis) (fun j => ckBlock_smooth _ _ _ _ _ (hθ j) (hH j))

omit [T2Space K] in
theorem ckGlueMap_contraction (L : ℕ → NNReal) (M : ℕ → ℝ)
    (hloc : LocallyFinite (fun j => tsupport (θ j)))
    (hdis : ∀ i j, i ≠ j → Disjoint (tsupport (θ i)) (tsupport (θ j)))
    (hθ : ∀ j, ContDiff ℝ ∞ (θ j)) (hH : ∀ j, ContDiff ℝ ∞ (H j))
    (hθLip : ∀ j, LipschitzWith (L j) (θ j)) (hHLip : ∀ j, LipschitzWith 1 (H j))
    (hθunit : ∀ j x, 0 ≤ θ j x ∧ θ j x ≤ 1) (hbound : ∀ j z, ‖H j z‖ ≤ M j)
    (hbudget : ∀ j, (L j:ℝ)*M j+(b j:ℝ)⁻¹ ≤ 1) :
    LipschitzWith 1 (ckGlueMap t n s b θ H) :=
  glueMap_contraction _ (ckGlueMap_locallyFinite t n s b θ H hloc)
    (ckGlueMap_disjoint t n s b θ H hdis)
    (fun j => ckBlock_smooth _ _ _ _ _ (hθ j) (hH j))
    (fun j => ckBlock_contraction _ _ _ _ _ _ _ (hθLip j) (hHLip j)
      (hθunit j) (hbound j) (hbudget j))

omit [T2Space K] [CompactSpace K] in
theorem ckGlueMap_zero (hθzero : ∀ j, θ j 0 = 0) : ckGlueMap t n s b θ H 0 = 0 := by
  apply glueMap_eq_zero
  intro i
  simp [ckBlock,hθzero]

theorem ckGlueMap_chart (ht : ∀ j i, s j i ≠ t) (c : ℕ → ℝ)
    (hb : ∀ j, b j ≠ 0)
    (hdis : ∀ i j, i ≠ j → Disjoint (tsupport (θ i)) (tsupport (θ j)))
    (hθone : ∀ j, θ j (c j) = 1) (j : ℕ) :
    ∃ A : (Fin (n j) → ℝ) →ₗ[ℝ] C(K,ℝ), ∃ f₀ : C(K,ℝ),
      Isometry (fun z => f₀ + A z) ∧
      ∀ z, ckGlueMap t n s b θ H (f₀ + A ((b j:ℝ) • z)) = H j z := by
  obtain ⟨A,f₀,hA,heval,hP⟩ := exists_affine_isometric_chart (s j) t (ht j) (c j)
  refine ⟨A,f₀,hA,?_⟩
  intro z
  let f := f₀ + A ((b j:ℝ) • z)
  have hf : f t = c j := heval _
  have hzero : ∀ i, i ≠ j → θ i (c j) = 0 := by
    intro i hi
    by_contra! h
    have H1 : c j ∈ tsupport (θ i) := subset_tsupport _ h
    have H2 : c j ∈ tsupport (θ j) := subset_tsupport _ (by change θ j (c j) ≠ 0; rw [hθone]; norm_num)
    exact (Set.disjoint_left.mp (hdis i j hi)) H1 H2
  change ckGlueMap t n s b θ H f = H j z
  have hB : ckGlueMap t n s b θ H f = ckBlock (s j) t (b j) (θ j) (H j) f := by
    apply glueMap_eq_block
    intro i hi
    simp [ckBlock,hf,hzero i hi]
  have hPf : evaluation (s j) f = (b j:ℝ) • z := hP _
  rw [hB,ckBlock,hf,hθone,one_smul,scaledEvaluation,hPf,smul_smul,inv_mul_cancel₀]
  · simp
  · exact_mod_cast hb j

/-- Full global smooth gluing with explicit cutoff hypotheses. -/
theorem ck_glue_with_cutoffs (ht : ∀ j i, s j i ≠ t) (c : ℕ → ℝ)
    (L : ℕ → NNReal) (M : ℕ → ℝ) (hb : ∀ j, b j ≠ 0)
    (hloc : LocallyFinite (fun j => tsupport (θ j)))
    (hdis : ∀ i j, i ≠ j → Disjoint (tsupport (θ i)) (tsupport (θ j)))
    (hθ : ∀ j, ContDiff ℝ ∞ (θ j)) (hH : ∀ j, ContDiff ℝ ∞ (H j))
    (hθLip : ∀ j, LipschitzWith (L j) (θ j)) (hHLip : ∀ j, LipschitzWith 1 (H j))
    (hθunit : ∀ j x, 0 ≤ θ j x ∧ θ j x ≤ 1) (hbound : ∀ j z, ‖H j z‖ ≤ M j)
    (hbudget : ∀ j, (L j:ℝ)*M j+(b j:ℝ)⁻¹ ≤ 1)
    (hθone : ∀ j, θ j (c j) = 1) (hθzero : ∀ j, θ j 0 = 0) :
    ∃ F : C(K,ℝ) → Y, ContDiff ℝ ∞ F ∧ LipschitzWith 1 F ∧ F 0 = 0 ∧
      ∀ j, ∃ A : (Fin (n j) → ℝ) →ₗ[ℝ] C(K,ℝ), ∃ f₀ : C(K,ℝ),
        Isometry (fun z => f₀ + A z) ∧
        ∀ z, F (f₀ + A ((b j:ℝ) • z)) = H j z := by
  exact ⟨ckGlueMap t n s b θ H,ckGlueMap_smooth t n s b θ H hloc hdis hθ hH,
    ckGlueMap_contraction t n s b θ H L M hloc hdis hθ hH hθLip hHLip hθunit hbound hbudget,
    ckGlueMap_zero t n s b θ H hθzero,
    ckGlueMap_chart t n s b θ H ht c hb hdis hθone⟩

end
end FarmerJohnson.CK
#print axioms FarmerJohnson.CK.ckGlueMap_locallyFinite
#print axioms FarmerJohnson.CK.ckGlueMap_disjoint
#print axioms FarmerJohnson.CK.ckGlueMap_smooth
#print axioms FarmerJohnson.CK.ckGlueMap_contraction
#print axioms FarmerJohnson.CK.ckGlueMap_zero
#print axioms FarmerJohnson.CK.ckGlueMap_chart
#print axioms FarmerJohnson.CK.ck_glue_with_cutoffs
