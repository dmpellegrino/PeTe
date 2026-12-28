import FarmerJohnson.L1HeadTail
import FarmerJohnson.CKCompactGlue

/-! Smooth ℓ₁ gluing with locally finite disjoint scalar cutoffs.
The exact head-tail sum estimate keeps the full Lipschitz budget,
rather than requiring a loss from the tail block. -/
noncomputable section
open scoped NNReal ContDiff ENNReal
open Set Filter Topology
namespace FarmerJohnson.L1Smooth
open Summing CK

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
variable (n : ℕ → ℕ) (θ : ℕ → ℝ → ℝ) (H : ∀ j, Vec (n j) → Y)

def block (j : ℕ) (z : RealL1) : Y := θ j (headCLM z) • H j (tailCLM (n j) z)

def glue : RealL1 → Y := glueMap (block n θ H)

theorem block_smooth (j : ℕ) (hθ : ContDiff ℝ ∞ (θ j)) (hH : ContDiff ℝ ∞ (H j)) :
    ContDiff ℝ ∞ (block n θ H j) :=
  (hθ.comp headCLM.contDiff).smul (hH.comp (tailCLM (n j)).contDiff)

theorem block_tsupport_subset (j : ℕ) :
    tsupport (block n θ H j) ⊆ headCLM ⁻¹' tsupport (θ j) := by
  apply closure_minimal _ ((isClosed_tsupport (θ j)).preimage headCLM.continuous)
  intro z hz
  apply subset_tsupport
  intro h
  exact hz (by simp [block,h])

theorem block_contraction (j : ℕ) (L : NNReal) (M : ℝ)
    (hθ : LipschitzWith L (θ j)) (hH : LipschitzWith 1 (H j))
    (hunit : ∀ x, 0 ≤ θ j x ∧ θ j x ≤ 1) (hbound : ∀ x, ‖H j x‖ ≤ M)
    (hbudget : (L:ℝ)*M ≤ 1) : LipschitzWith 1 (block n θ H j) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [NNReal.coe_one,one_mul,dist_eq_norm]
  let a := headCLM x
  let b := headCLM y
  let u := tailCLM (n j) x
  let v := tailCLM (n j) y
  change ‖θ j a • H j u - θ j b • H j v‖ ≤ dist x y
  have hdecomp : θ j a • H j u - θ j b • H j v =
      (θ j a-θ j b) • H j u + θ j b • (H j u-H j v) := by
    rw [sub_smul,smul_sub]
    abel
  have hθab : |θ j a-θ j b| ≤ (L:ℝ)*dist a b := by
    simpa only [Real.dist_eq] using hθ.dist_le_mul a b
  have hHuv : ‖H j u-H j v‖ ≤ dist u v := by
    simpa only [dist_eq_norm,NNReal.coe_one,one_mul] using hH.dist_le_mul u v
  rw [hdecomp]
  calc
    _ ≤ ‖(θ j a-θ j b) • H j u‖ + ‖θ j b • (H j u-H j v)‖ := norm_add_le _ _
    _ = |θ j a-θ j b| * ‖H j u‖ + θ j b * ‖H j u-H j v‖ := by
      rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_of_nonneg (hunit b).1]
    _ ≤ ((L:ℝ)*dist a b)*M + 1*dist u v :=
      add_le_add (mul_le_mul hθab (hbound u) (norm_nonneg _) (by positivity))
        (mul_le_mul (hunit b).2 hHuv (norm_nonneg _) zero_le_one)
    _ = ((L:ℝ)*M)*dist a b + dist u v := by ring
    _ ≤ dist a b + dist u v := by
      apply add_le_add_right
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hbudget (dist_nonneg : 0 ≤ dist a b)
    _ ≤ dist x y := head_tail_dist_le (n j) x y

theorem glue_locallyFinite (hloc : LocallyFinite (fun j => tsupport (θ j))) :
    LocallyFinite (fun j => tsupport (block n θ H j)) :=
  (hloc.preimage_continuous headCLM.continuous).subset (block_tsupport_subset n θ H)

theorem glue_disjoint (hdis : ∀ i j, i ≠ j → Disjoint (tsupport (θ i)) (tsupport (θ j))) :
    ∀ i j, i ≠ j → Disjoint (tsupport (block n θ H i)) (tsupport (block n θ H j)) := by
  intro i j hij
  exact ((hdis i j hij).preimage headCLM).mono (block_tsupport_subset n θ H i)
    (block_tsupport_subset n θ H j)

theorem glue_chart (c : ℕ → ℝ) (hone : ∀ j, θ j (c j) = 1)
    (hdis : ∀ i j, i ≠ j → Disjoint (tsupport (θ i)) (tsupport (θ j)))
    (j : ℕ) (x : Vec (n j)) : glue n θ H (chart (n j) (c j) x) = H j x := by
  have hzero (i : ℕ) (hi : i ≠ j) : θ i (c j) = 0 := by
    by_contra! h
    exact (disjoint_left.mp (hdis i j hi)) (subset_tsupport _ h)
      (subset_tsupport _ (by change θ j (c j) ≠ 0; rw [hone]; norm_num))
  unfold glue
  rw [glueMap_eq_block _ j _ (fun i hi => by
    simp only [block,chart_head,hzero i hi,zero_smul])]
  simp only [block,chart_head,hone,one_smul,chart_tail]

theorem glue_compact [CompleteSpace Y] (M : ℕ → ℝ)
    (hloc : LocallyFinite (fun j => tsupport (θ j)))
    (hdis : ∀ i j, i ≠ j → Disjoint (tsupport (θ i)) (tsupport (θ j)))
    (hunit : ∀ j x, 0 ≤ θ j x ∧ θ j x ≤ 1)
    (hcomp : ∀ j, IsCompact (closure (range (H j))))
    (hbound : ∀ j x, ‖H j x‖ ≤ M j) (hlim : Tendsto M atTop (𝓝 0)) :
    IsCompact (closure (range (glue n θ H))) := by
  apply isCompact_of_totallyBounded_isClosed _ isClosed_closure
  apply TotallyBounded.closure
  apply (small_union_totallyBounded (fun j => scaledCompactImage (H j)) M
    (fun j => (scaledCompactImage_compact (H j) (hcomp j)).totallyBounded)
    (fun j _ h => scaledCompactImage_norm_le (H j) (M j) (hbound j) h) hlim).subset
  rintro z ⟨x,rfl⟩
  rcases glueMap_eventually_block_or_zero _ (glue_locallyFinite n θ H hloc)
    (glue_disjoint n θ H hdis) x with ⟨j,hj⟩|hz
  · right
    refine mem_iUnion.mpr ⟨j,?_⟩
    exact ⟨(θ j (headCLM x),H j (tailCLM (n j) x)),
      ⟨hunit j _,subset_closure ⟨_,rfl⟩⟩,hj.eq_of_nhds.symm⟩
  · exact Or.inl hz.eq_of_nhds

/-- Smooth compact gluing on actual ℓ₁ recovers every supplied block by
an affine contraction of its finite domain. -/
theorem exists_smooth_compact_glue [CompleteSpace Y]
    (H : ∀ j, Vec (n j) → Y) (M : ℕ → ℝ) (hM : ∀ j, 0 ≤ M j)
    (hlim : Tendsto M atTop (𝓝 0))
    (hH : ∀ j, ContDiff ℝ ∞ (H j)) (hLip : ∀ j, LipschitzWith 1 (H j))
    (hcomp : ∀ j, IsCompact (closure (range (H j))))
    (hbound : ∀ j x, ‖H j x‖ ≤ M j) :
    ∃ F : RealL1 → Y, ContDiff ℝ ∞ F ∧ LipschitzWith 1 F ∧
      IsCompact (closure (range F)) ∧ ∃ c : ℕ → ℝ, ∀ j x, F (chart (n j) (c j) x) = H j x := by
  obtain ⟨θ,c,L,hs,hL,hunit,hone,_,hbudget,hloc,hdis⟩ :=
    exists_placed_cutoffs (fun _ => 2) M (fun _ => by norm_num) hM
  let F := glue n θ H
  have hloc' := glue_locallyFinite n θ H hloc
  have hdis' := glue_disjoint n θ H hdis
  refine ⟨F,glueMap_smooth _ hloc' hdis' (fun j => block_smooth n θ H j (hs j) (hH j)),
    glueMap_contraction _ hloc' hdis' (fun j => block_smooth n θ H j (hs j) (hH j)) ?_,
    glue_compact n θ H M hloc hdis hunit hcomp hbound hlim, c, glue_chart n θ H c hone hdis⟩
  intro j
  apply block_contraction n θ H j (L j) (M j) (hL j) (hLip j) (hunit j) (hbound j)
  have Hbudget := hbudget j
  norm_num at Hbudget
  linarith

#print axioms FarmerJohnson.L1Smooth.block_smooth
#print axioms FarmerJohnson.L1Smooth.block_tsupport_subset
#print axioms FarmerJohnson.L1Smooth.block_contraction
#print axioms FarmerJohnson.L1Smooth.glue_locallyFinite
#print axioms FarmerJohnson.L1Smooth.glue_disjoint
#print axioms FarmerJohnson.L1Smooth.glue_chart
#print axioms FarmerJohnson.L1Smooth.glue_compact
#print axioms FarmerJohnson.L1Smooth.exists_smooth_compact_glue
end FarmerJohnson.L1Smooth
