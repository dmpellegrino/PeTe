import FarmerJohnson.CKCutoffEstimate
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.LocallyFinite

/-! Smooth contractions with disjoint locally finite closed supports
may be glued by their pointwise sum. The genuine Fréchet derivative
has norm at most one everywhere, so the mean-value theorem gives a
global contraction, including across different supports. -/
open scoped BigOperators ContDiff
open Filter Topology
namespace FarmerJohnson.CK
noncomputable section

variable {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
variable {J : Type*}

def glueMap (B : J → E → Y) (x : E) : Y := ∑' j, B j x

omit [NormedSpace ℝ E] [NormedSpace ℝ Y] [NormedAddCommGroup E] in
theorem glueMap_eq_block (B : J → E → Y) (j : J) (x : E)
    (h : ∀ i, i ≠ j → B i x = 0) : glueMap B x = B j x :=
  tsum_eq_single j h

omit [NormedSpace ℝ E] [NormedSpace ℝ Y] [NormedAddCommGroup E] in
theorem glueMap_eq_zero (B : J → E → Y) (x : E) (h : ∀ i, B i x = 0) :
    glueMap B x = 0 := by
  rw [glueMap, tsum_congr h, tsum_zero]

omit [NormedSpace ℝ E] [NormedSpace ℝ Y] in
theorem block_zero_outside_tsupport (B : E → Y) (x : E)
    (hx : x ∉ tsupport B) : B x = 0 := by
  by_contra! h
  exact hx (subset_tsupport B h)

omit [NormedSpace ℝ E] [NormedSpace ℝ Y] in
/-- Local finiteness and disjointness of topological supports imply
that near every point the glue is either one block or identically zero. -/
theorem glueMap_eventually_block_or_zero (B : J → E → Y)
    (hloc : LocallyFinite (fun j => tsupport (B j)))
    (hdis : ∀ i j, i ≠ j → Disjoint (tsupport (B i)) (tsupport (B j)))
    (x : E) : (∃ j, glueMap B =ᶠ[𝓝 x] B j) ∨ glueMap B =ᶠ[𝓝 x] (fun _ => 0) := by
  classical
  by_cases hx : ∃ j, x ∈ tsupport (B j)
  · obtain ⟨j,hj⟩ := hx
    left
    refine ⟨j,?_⟩
    let U : Set E := ⋃ i : {i : J // i ≠ j}, tsupport (B i.val)
    have hU : IsClosed U :=
      (hloc.comp_injective Subtype.val_injective).isClosed_iUnion (fun i => isClosed_tsupport (B i.val))
    have hxU : x ∉ U := by
      intro h
      obtain ⟨i,hi⟩ := Set.mem_iUnion.mp h
      exact (Set.disjoint_left.mp (hdis i.val j i.property)) hi hj
    have H := hU.isOpen_compl.mem_nhds hxU
    filter_upwards [H] with y hy
    apply glueMap_eq_block
    intro i hi
    apply block_zero_outside_tsupport
    intro h
    exact hy (Set.mem_iUnion.mpr ⟨⟨i,hi⟩,h⟩)
  · right
    let U : Set E := ⋃ j, tsupport (B j)
    have hU : IsClosed U := hloc.isClosed_iUnion fun j => isClosed_tsupport (B j)
    have hxU : x ∉ U := fun h => hx (Set.mem_iUnion.mp h)
    have H := hU.isOpen_compl.mem_nhds hxU
    filter_upwards [H] with y hy
    apply glueMap_eq_zero
    intro i
    apply block_zero_outside_tsupport
    exact fun h => hy (Set.mem_iUnion.mpr ⟨i,h⟩)

theorem glueMap_smooth (B : J → E → Y)
    (hloc : LocallyFinite (fun j => tsupport (B j)))
    (hdis : ∀ i j, i ≠ j → Disjoint (tsupport (B i)) (tsupport (B j)))
    (hsmooth : ∀ j, ContDiff ℝ ∞ (B j)) : ContDiff ℝ ∞ (glueMap B) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  rcases glueMap_eventually_block_or_zero B hloc hdis x with ⟨j,hj⟩|hz
  · exact (hsmooth j).contDiffAt.congr_of_eventuallyEq hj
  · exact (contDiff_const : ContDiff ℝ ∞ (fun _ : E => (0:Y))).contDiffAt.congr_of_eventuallyEq hz

theorem glueMap_fderiv_norm_le (B : J → E → Y)
    (hloc : LocallyFinite (fun j => tsupport (B j)))
    (hdis : ∀ i j, i ≠ j → Disjoint (tsupport (B i)) (tsupport (B j)))
    (hLip : ∀ j, LipschitzWith 1 (B j)) (x : E) :
    ‖fderiv ℝ (glueMap B) x‖ ≤ 1 := by
  rcases glueMap_eventually_block_or_zero B hloc hdis x with ⟨j,hj⟩|hz
  · rw [hj.fderiv_eq]
    simpa only [NNReal.coe_one] using (norm_fderiv_le_of_lipschitz ℝ (hLip j) (x₀ := x))
  · rw [hz.fderiv_eq]
    simp

/-- The global contraction theorem, with no missing cross-support
distance estimate: smoothness and the local derivative bound combine
through the actual Banach-space mean-value theorem. -/
theorem glueMap_contraction (B : J → E → Y)
    (hloc : LocallyFinite (fun j => tsupport (B j)))
    (hdis : ∀ i j, i ≠ j → Disjoint (tsupport (B i)) (tsupport (B j)))
    (hsmooth : ∀ j, ContDiff ℝ ∞ (B j)) (hLip : ∀ j, LipschitzWith 1 (B j)) :
    LipschitzWith 1 (glueMap B) := by
  apply lipschitzWith_of_nnnorm_fderiv_le ((glueMap_smooth B hloc hdis hsmooth).differentiable (by norm_num))
  intro x
  exact_mod_cast glueMap_fderiv_norm_le B hloc hdis hLip x

end
end FarmerJohnson.CK
#print axioms FarmerJohnson.CK.glueMap_eq_block
#print axioms FarmerJohnson.CK.glueMap_eq_zero
#print axioms FarmerJohnson.CK.block_zero_outside_tsupport
#print axioms FarmerJohnson.CK.glueMap_eventually_block_or_zero
#print axioms FarmerJohnson.CK.glueMap_smooth
#print axioms FarmerJohnson.CK.glueMap_fderiv_norm_le
#print axioms FarmerJohnson.CK.glueMap_contraction
