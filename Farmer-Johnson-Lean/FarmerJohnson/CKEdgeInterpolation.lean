import FarmerJohnson.CKWeightedVertexMetric
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic

/-! Elementary affine edge interpolation and compactness of finite
metric graph realizations covered by compact intervals. -/
open Set Metric
namespace FarmerJohnson.CK
noncomputable section

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

def edgeInterpolation (x y : X) (l t : ℝ) : X :=
  (1-t/l) • x + (t/l) • y

theorem edgeInterpolation_zero (x y : X) (l : ℝ) : edgeInterpolation x y l 0 = x := by
  simp [edgeInterpolation]

theorem edgeInterpolation_length (x y : X) {l : ℝ} (hl : 0 < l) :
    edgeInterpolation x y l l = y := by
  simp [edgeInterpolation,hl.ne']

theorem edgeInterpolation_sub (x y : X) (l s t : ℝ) :
    edgeInterpolation x y l s - edgeInterpolation x y l t = ((s-t)/l) • (y-x) := by
  simp only [edgeInterpolation,sub_div,sub_smul,one_smul,smul_sub]
  abel

theorem edgeInterpolation_dist_le (x y : X) {l : ℝ} (hl : 0 < l)
    (hxy : dist x y ≤ l) (s t : ℝ) :
    dist (edgeInterpolation x y l s) (edgeInterpolation x y l t) ≤ |s-t| := by
  rw [dist_eq_norm,edgeInterpolation_sub,norm_smul,Real.norm_eq_abs,abs_div,abs_of_pos hl,
    ← dist_eq_norm,dist_comm y x]
  calc
    |s-t| / l * dist x y ≤ |s-t| / l * l :=
      mul_le_mul_of_nonneg_left hxy (div_nonneg (abs_nonneg _) hl.le)
    _ = |s-t| := div_mul_cancel₀ _ hl.ne'

theorem edgeInterpolation_norm_le (x y : X) {l t B : ℝ} (hl : 0 < l)
    (ht : t ∈ Icc 0 l) (hx : ‖x‖ ≤ B) (hy : ‖y‖ ≤ B) :
    ‖edgeInterpolation x y l t‖ ≤ B := by
  have ht0 : 0 ≤ t/l := div_nonneg ht.1 hl.le
  have ht1 : t/l ≤ 1 := (div_le_iff₀ hl).2 (by simpa using ht.2)
  have hsub : 0 ≤ 1-t/l := sub_nonneg.mpr ht1
  calc
    _ ≤ ‖(1-t/l) • x‖ + ‖(t/l) • y‖ := norm_add_le _ _
    _ = (1-t/l)*‖x‖+(t/l)*‖y‖ := by rw [norm_smul,norm_smul,Real.norm_of_nonneg hsub,Real.norm_of_nonneg ht0]
    _ ≤ (1-t/l)*B+(t/l)*B := add_le_add
      (mul_le_mul_of_nonneg_left hx hsub) (mul_le_mul_of_nonneg_left hy ht0)
    _ = B := by ring

theorem edgeInterpolation_lipschitz (x y : X) {l : ℝ} (hl : 0 < l)
    (hxy : dist x y ≤ l) :
    LipschitzWith 1 (edgeInterpolation x y l) := by
  apply LipschitzWith.of_dist_le_mul
  intro s t
  simpa [Real.dist_eq] using edgeInterpolation_dist_le x y hl hxy s t

variable {G E V : Type*} [MetricSpace G] [Finite E] [Finite V]

/-- A finite union of edge charts and vertices is compact. -/
theorem edge_chart_cover_compact (v : V → G) (l : E → ℝ)
    (chart : ∀ e : E, Icc (0:ℝ) (l e) → G)
    (hc : ∀ e, Continuous (chart e))
    (hcover : ∀ g : G, (∃ i, g = v i) ∨ ∃ e t, g = chart e t) :
    CompactSpace G := by
  have hvr : IsCompact (range v) := (finite_range v).isCompact
  have he : IsCompact (⋃ e, range (chart e)) := by
    apply isCompact_iUnion
    intro e
    letI : CompactSpace (Icc (0:ℝ) (l e)) := isCompact_iff_compactSpace.mp isCompact_Icc
    exact isCompact_range (hc e)
  have hu : range v ∪ (⋃ e, range (chart e)) = (univ : Set G) := by
    ext g
    simp only [mem_union,mem_iUnion,mem_range,mem_univ,iff_true]
    rcases hcover g with ⟨i,hi⟩ | ⟨e,t,ht⟩
    · exact Or.inl ⟨i,hi.symm⟩
    · exact Or.inr ⟨e,t,ht.symm⟩
  exact ⟨hu ▸ hvr.union he⟩

end
end FarmerJohnson.CK
#print axioms FarmerJohnson.CK.edgeInterpolation_zero
#print axioms FarmerJohnson.CK.edgeInterpolation_length
#print axioms FarmerJohnson.CK.edgeInterpolation_sub
#print axioms FarmerJohnson.CK.edgeInterpolation_dist_le
#print axioms FarmerJohnson.CK.edgeInterpolation_norm_le
#print axioms FarmerJohnson.CK.edgeInterpolation_lipschitz
#print axioms FarmerJohnson.CK.edge_chart_cover_compact
