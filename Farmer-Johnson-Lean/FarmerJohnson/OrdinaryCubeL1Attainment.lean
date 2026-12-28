import FarmerJohnson.OrdinaryMetricCube
import Mathlib.Topology.Order.IsLUB

/-! Selecting near-extremal cubical contractions, translating their
origin to zero, extending by clipped interpolation, and gluing them
on actual scalar ℓ₁. The selection works at an infinite supremum as well. -/
noncomputable section
open scoped ENNReal BigOperators Topology
open Filter
namespace FarmerJohnson.Summing

variable {α β : Type*} [PseudoMetricSpace α] [PseudoMetricSpace β]

/-- The extended Lipschitz summing norm depends only on target
distances between images, not the absolute positions. -/
theorem piLExtended_congr_dist (S T : α → β) (p : ℝ)
    (h : ∀ x y, dist (S x) (S y)=dist (T x) (T y)) :
    piLExtended S p=piLExtended T p := by
  have hC (C : ℝ) : Admissible S p C ↔ Admissible T p C := by
    unfold Admissible TestAdmissible poweredNumerator
    simp only [h]
  unfold piLExtended
  congr 1
  ext r
  constructor
  · rintro ⟨c,rfl⟩
    exact ⟨⟨c.val,c.property.1,(hC _).mp c.property.2⟩,rfl⟩
  · rintro ⟨c,rfl⟩
    exact ⟨⟨c.val,c.property.1,(hC _).mpr c.property.2⟩,rfl⟩

end FarmerJohnson.Summing

namespace FarmerJohnson.OrdinaryMetricCube
open Summing WeightedInterpolation BlockGluing

variable {H Y : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

def origin (n : ℕ) : Cube (Fin n) := ⟨fun _ => false⟩

def pointedAssignment {n : ℕ} (A : Cube (Fin n) → H) : Vertices n → H :=
  fun v => A ⟨v⟩-A (origin n)

omit [NormedSpace ℝ H] in
theorem pointedAssignment_edgeBound {n : ℕ} (A : Cube (Fin n) → H) (hA : LipschitzWith 1 A) :
    edgeBound (fun _ => 1) (pointedAssignment A) := by
  intro j x y h
  unfold pointedAssignment
  rw [sub_sub_sub_cancel_right]
  have hd : dist (Cube.mk x : Cube (Fin n)) (Cube.mk y) ≤ 1 := by
    rw [cube_dist,CubeInvariant.hammingDist,Finset.sum_eq_single j]
    · split <;> norm_num
    · intro i hi hij
      simp [h i hij]
    · simp
  have hh' : ‖A ⟨x⟩-A ⟨y⟩‖ ≤ dist (Cube.mk x : Cube (Fin n)) (Cube.mk y) := by
    simpa only [NNReal.coe_one,one_mul,dist_eq_norm] using hA.dist_le_mul ⟨x⟩ ⟨y⟩
  exact hh'.trans hd

/-- Clipped multilinear extension of the translated cube map to finite ℓ₁. -/
def pointedExtension {n : ℕ} (A : Cube (Fin n) → H) : PiLp 1 (fun _ : Fin n => ℝ) → H :=
  fun z => globalExtension n (pointedAssignment A) (fun i => z i)

theorem pointedExtension_zero {n : ℕ} (A : Cube (Fin n) → H) :
    pointedExtension A 0=0 := by
  have h := globalExtension_vertex n (pointedAssignment A) (fun _ => false)
  change globalExtension n (pointedAssignment A) (fun _ => (0:ℝ)) =
    A (origin n)-A (origin n) at h
  simpa only [pointedExtension,PiLp.zero_apply,sub_self] using h

theorem pointedExtension_embedding {n : ℕ} (A : Cube (Fin n) → H) (v : Cube (Fin n)) :
    pointedExtension A (embedding v)=A v-A (origin n) := by
  rcases v with ⟨v⟩
  exact globalExtension_vertex n (pointedAssignment A) v

theorem pointedExtension_lipschitz {n : ℕ} (A : Cube (Fin n) → H) (hA : LipschitzWith 1 A) :
    LipschitzWith 1 (pointedExtension A) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [NNReal.coe_one,one_mul,dist_eq_norm]
  have h := globalExtension_weighted_bound n (fun _ => 1) (pointedAssignment A)
    (fun _ => zero_le_one) (pointedAssignment_edgeBound A hA) (fun i => x i) (fun i => y i)
  have heq : ‖x-y‖ = ∑ i, |x i-y i| := by
    rw [PiLp.norm_eq_of_L1]
    rfl
  rw [dist_eq_norm,heq]
  simpa only [pointedExtension,one_mul] using h

/-- No summing norm is lost when extending a translated cube. -/
theorem cube_norm_le_pointedExtension (U : H →ₗ[ℝ] Y) (p : ℝ) (hp : 0 < p)
    {n : ℕ} (A : Cube (Fin n) → H) :
    piLExtended (U ∘ A) p ≤ piLExtended (U ∘ pointedExtension A) p := by
  have heq : piLExtended (U ∘ A) p =
      piLExtended ((U ∘ pointedExtension A) ∘ embedding) p := by
    apply piLExtended_congr_dist
    intro x y
    simp only [Function.comp_apply,pointedExtension_embedding,map_sub,dist_eq_norm,
      sub_sub_sub_cancel_right]
  rw [heq]
  exact piLExtended_precompose _ _ embedding_isometry.lipschitz p hp

omit [NormedSpace ℝ H] [NormedSpace ℝ Y] in
/-- There is a countable family of cubical contractions whose values
have exactly the full extended supremum. -/
theorem exists_cube_sequence (T : H → Y) (p : ℝ) :
    ∃ q : ℕ → CubeTests H, (⨆ j, cubeTestValue T p (q j))=cubeTestSup T p := by
  let s := Set.range (cubeTestValue T p)
  have hn : s.Nonempty := by
    let q : CubeTests H := ⟨0,⟨fun _ => 0, by
      apply LipschitzWith.of_dist_le_mul
      intro x y
      simp [dist_nonneg]⟩⟩
    exact ⟨_,q,rfl⟩
  obtain ⟨u,hu,hlim,hmem⟩ := exists_seq_tendsto_sSup hn (show BddAbove s from ⟨⊤,fun _ _ => le_top⟩)
  choose q hq using hmem
  refine ⟨q,le_antisymm (iSup_le fun j => le_iSup (cubeTestValue T p) (q j)) ?_⟩
  have ht : Tendsto (fun j => cubeTestValue T p (q j)) atTop (𝓝 (cubeTestSup T p)) := by
    simpa only [hq,cubeTestSup,s,iSup] using hlim
  exact le_of_tendsto ht (Filter.Eventually.of_forall fun j => le_iSup (fun k : ℕ => cubeTestValue T p (q k)) j)

variable [CompleteSpace H]

/-- A single contraction on genuine ℓ₁ simultaneously recovers the
entire supremum of the ordinary cube tests. -/
theorem exists_realL1_recover_cubeTestSup (U : H →ₗ[ℝ] Y) (p : ℝ) (hp : 0 < p) :
    ∃ F : RealL1 → H, LipschitzWith 1 F ∧
      cubeTestSup U p ≤ piLExtended (U ∘ F) p := by
  obtain ⟨q,hq⟩ := exists_cube_sequence U p
  let n : ℕ → ℕ := fun j => (q j).1
  let A : ∀ j, Cube (Fin (n j)) → H := fun j => (q j).2.val
  let F : ∀ j, FiniteBlock n j → H := fun j => pointedExtension (A j)
  have hF (j : ℕ) : LipschitzWith 1 (F j) := pointedExtension_lipschitz _ (q j).2.property
  have h0 (j : ℕ) : F j 0=0 := pointedExtension_zero _
  let G := glueRealL1 n F
  refine ⟨G,glueRealL1_contraction n F hF h0,?_⟩
  rw [← hq]
  apply iSup_le
  intro j
  have h1 : cubeTestValue U p (q j) ≤ piLExtended (U ∘ F j) p :=
    cube_norm_le_pointedExtension U p hp (A j)
  have h2 := piLExtended_precompose (U ∘ G) (insertBlock n j)
    (insertBlock_contraction n j) p hp
  have heq : (U ∘ G) ∘ insertBlock n j = U ∘ F j := by
    funext x
    simp only [G,Function.comp_apply,glueRealL1_insert n F h0]
  rw [heq] at h2
  exact h1.trans h2

/-- When ordinary cube recovery identifies the supremum with the
summing norm, this map attains that norm, including the infinite case. -/
theorem exists_realL1_attaining (U : H →ₗ[ℝ] Y) (p : ℝ) (hp : 0 < p)
    (hrecover : cubeTestSup U p=piLExtended U p) :
    ∃ F : RealL1 → H, LipschitzWith 1 F ∧ piLExtended (U ∘ F) p=piLExtended U p := by
  obtain ⟨F,hF,h⟩ := exists_realL1_recover_cubeTestSup U p hp
  rw [hrecover] at h
  exact ⟨F,hF,le_antisymm (piLExtended_precompose U F hF p hp) h⟩

end FarmerJohnson.OrdinaryMetricCube
end

#print axioms FarmerJohnson.Summing.piLExtended_congr_dist
#print axioms FarmerJohnson.OrdinaryMetricCube.pointedAssignment_edgeBound
#print axioms FarmerJohnson.OrdinaryMetricCube.pointedExtension_zero
#print axioms FarmerJohnson.OrdinaryMetricCube.pointedExtension_embedding
#print axioms FarmerJohnson.OrdinaryMetricCube.pointedExtension_lipschitz
#print axioms FarmerJohnson.OrdinaryMetricCube.cube_norm_le_pointedExtension
#print axioms FarmerJohnson.OrdinaryMetricCube.exists_cube_sequence
#print axioms FarmerJohnson.OrdinaryMetricCube.exists_realL1_recover_cubeTestSup
#print axioms FarmerJohnson.OrdinaryMetricCube.exists_realL1_attaining
