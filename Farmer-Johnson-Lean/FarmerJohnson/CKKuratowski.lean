import FarmerJohnson.CKRetraction
import Mathlib.Topology.Order.Lattice

/-! The compact graph's full Kuratowski embedding in continuous
sup-norm functions, the translated finite vertex embedding, and the
explicit coordinatewise McShane extension via finite minima. -/
open scoped BigOperators
namespace FarmerJohnson.CK
noncomputable section
variable {G : Type*} [MetricSpace G] [CompactSpace G]

def graphKuratowski (g : G) : C(G,ℝ) :=
  ⟨fun s => dist g s,continuous_const.dist continuous_id⟩

omit [CompactSpace G] in
theorem graphKuratowski_apply (g s : G) : graphKuratowski g s = dist g s := rfl

theorem graphKuratowski_isometry : Isometry (graphKuratowski : G → C(G,ℝ)) := by
  apply isometry_iff_dist_eq.mpr
  intro x y
  apply le_antisymm
  · apply (ContinuousMap.dist_le dist_nonneg).2
    intro s
    rw [graphKuratowski_apply,graphKuratowski_apply,Real.dist_eq,abs_le]
    constructor
    · linarith [dist_triangle y x s,dist_comm y x]
    · linarith [dist_triangle x y s]
  · have H := ContinuousMap.dist_apply_le_dist x (f := graphKuratowski x) (g := graphKuratowski y)
    rw [graphKuratowski_apply,graphKuratowski_apply,dist_self,Real.dist_eq,zero_sub,abs_neg,
      abs_of_nonneg dist_nonneg,dist_comm y x] at H
    exact H

variable {I : Type*} [Fintype I]

def vertexCoordinates (v : I → G) (root : I) (i : I) : I → ℝ :=
  fun j => dist (v i) (v j)-dist (v root) (v j)

omit [CompactSpace G] [Fintype I] in
theorem vertexCoordinates_root (v : I → G) (root : I) :
    vertexCoordinates v root root = 0 := by
  funext j
  simp [vertexCoordinates]

omit [CompactSpace G] in
theorem vertexCoordinates_dist (v : I → G) (root i j : I) :
    dist (vertexCoordinates v root i) (vertexCoordinates v root j) = dist (v i) (v j) := by
  apply le_antisymm
  · apply (dist_pi_le_iff dist_nonneg).2
    intro k
    rw [Real.dist_eq]
    change |dist (v i) (v k)-dist (v root) (v k)-(dist (v j) (v k)-dist (v root) (v k))| ≤ _
    rw [sub_sub_sub_cancel_right,abs_le]
    constructor
    · linarith [dist_triangle (v j) (v i) (v k),dist_comm (v j) (v i)]
    · linarith [dist_triangle (v i) (v j) (v k)]
  · have H := dist_le_pi_dist (vertexCoordinates v root i) (vertexCoordinates v root j) i
    rw [Real.dist_eq] at H
    change |dist (v i) (v i)-dist (v root) (v i)-(dist (v j) (v i)-dist (v root) (v i))| ≤ _ at H
    rw [sub_sub_sub_cancel_right,dist_self,zero_sub,abs_neg,abs_of_nonneg dist_nonneg,dist_comm] at H
    exact H

variable [Nonempty I]

def coordinateExtensionValue (v : I → G) (root : I) (z : I → ℝ) (s : G) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty
    (fun i => dist (v i) s+dist z (vertexCoordinates v root i))

def coordinateExtension (v : I → G) (root : I) (z : I → ℝ) : C(G,ℝ) :=
  ⟨coordinateExtensionValue v root z,
    Continuous.finset_inf'_apply Finset.univ_nonempty
      (fun _i _ => (continuous_const.dist continuous_id).add continuous_const)⟩

omit [CompactSpace G] in
theorem coordinateExtension_apply (v : I → G) (root : I) (z : I → ℝ) (s : G) :
    coordinateExtension v root z s = coordinateExtensionValue v root z s := rfl

omit [CompactSpace G] in
theorem coordinateExtensionValue_le (v : I → G) (root : I) (z : I → ℝ) (s : G) (i : I) :
    coordinateExtensionValue v root z s ≤ dist (v i) s+dist z (vertexCoordinates v root i) :=
  Finset.inf'_le _ (Finset.mem_univ i)

omit [CompactSpace G] in
theorem coordinateExtensionValue_add_bound (v : I → G) (root : I) (z w : I → ℝ) (s : G) :
    coordinateExtensionValue v root z s ≤ coordinateExtensionValue v root w s + dist z w := by
  obtain ⟨i,_,hi⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
    (fun i => dist (v i) s+dist w (vertexCoordinates v root i))
  change coordinateExtensionValue v root w s = _ at hi
  calc
    _ ≤ dist (v i) s+dist z (vertexCoordinates v root i) := coordinateExtensionValue_le v root z s i
    _ ≤ _ := by rw [hi]; linarith [dist_triangle z w (vertexCoordinates v root i)]

theorem coordinateExtension_lipschitz (v : I → G) (root : I) :
    LipschitzWith 1 (coordinateExtension v root) := by
  apply LipschitzWith.of_dist_le_mul
  intro z w
  rw [NNReal.coe_one,one_mul,ContinuousMap.dist_le dist_nonneg]
  intro s
  rw [coordinateExtension_apply,coordinateExtension_apply,Real.dist_eq,abs_le]
  constructor
  · linarith [coordinateExtensionValue_add_bound v root w z s,dist_comm w z]
  · linarith [coordinateExtensionValue_add_bound v root z w s]

omit [CompactSpace G] in
theorem coordinateExtension_at_vertex (v : I → G) (root i : I) :
    coordinateExtension v root (vertexCoordinates v root i) = graphKuratowski (v i) := by
  ext s
  rw [coordinateExtension_apply,graphKuratowski_apply]
  apply le_antisymm
  · exact (coordinateExtensionValue_le v root (vertexCoordinates v root i) s i).trans
      (by rw [dist_self,add_zero])
  · apply Finset.le_inf'
    intro j _
    rw [vertexCoordinates_dist]
    linarith [dist_triangle (v i) (v j) s]

end
end FarmerJohnson.CK
#print axioms FarmerJohnson.CK.graphKuratowski_isometry
#print axioms FarmerJohnson.CK.vertexCoordinates_root
#print axioms FarmerJohnson.CK.vertexCoordinates_dist
#print axioms FarmerJohnson.CK.coordinateExtension_lipschitz
#print axioms FarmerJohnson.CK.coordinateExtension_at_vertex
