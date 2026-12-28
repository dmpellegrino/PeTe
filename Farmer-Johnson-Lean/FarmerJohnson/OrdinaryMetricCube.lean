import FarmerJohnson.ZZZZZWeightedCubeMetricBridge
import FarmerJohnson.InfiniteBlockFlatten

/-! The genuine metric space of ordinary Hamming cubes, and the
connection between their extended summing norm and the finite powered
ordinary tests used in the weighted-cube transfer. -/
noncomputable section
open scoped ENNReal BigOperators
namespace FarmerJohnson.OrdinaryMetricCube
open Summing WeightedInterpolation

structure Cube (I : Type*) where
  bits : I → Bool

variable {I : Type*} [Fintype I]

def embedding (v : Cube I) : PiLp 1 (fun _ : I => ℝ) :=
  (WithLp.equiv 1 _).symm (fun i => vertexCoord (v.bits i))

omit [Fintype I] in
theorem embedding_injective : Function.Injective (embedding (I := I)) := by
  intro x y h
  cases x with
  | mk x =>
    cases y with
    | mk y =>
      congr
      funext i
      have hi := congrFun (congrArg (WithLp.equiv 1 _) h) i
      change vertexCoord (x i)=vertexCoord (y i) at hi
      cases hx : x i <;> cases hy : y i <;> simp [vertexCoord,hx,hy] at hi ⊢

instance : MetricSpace (Cube I) := MetricSpace.induced embedding embedding_injective inferInstance

theorem cube_dist (x y : Cube I) :
    dist x y = CubeInvariant.hammingDist x.bits y.bits := by
  change dist (embedding x) (embedding y) = _
  rw [PiLp.dist_eq_of_L1,CubeInvariant.hammingDist]
  apply Finset.sum_congr rfl
  intro i hi
  change |vertexCoord (x.bits i)-vertexCoord (y.bits i)| =
    if x.bits i=y.bits i then 0 else 1
  cases x.bits i <;> cases y.bits i <;> norm_num [vertexCoord]

theorem embedding_isometry : Isometry (embedding (I := I)) :=
  isometry_iff_dist_eq.mpr fun _ _ => rfl

/-- Relabel any finite coordinate set by Fin, preserving every Hamming distance. -/
def pack (I : Type*) [Fintype I] : (I → Bool) ≃ Cube (Fin (Fintype.card I)) where
  toFun v := ⟨fun i => v ((Fintype.equivFin I).symm i)⟩
  invFun v := fun i => v.bits (Fintype.equivFin I i)
  left_inv v := by funext i; simp
  right_inv v := by
    rcases v with ⟨v⟩
    change Cube.mk (fun i => v ((Fintype.equivFin I) ((Fintype.equivFin I).symm i))) = Cube.mk v
    apply congrArg Cube.mk
    funext i
    simp

theorem pack_dist (x y : I → Bool) :
    dist (pack I x) (pack I y) = CubeInvariant.hammingDist x y := by
  rw [cube_dist]
  unfold CubeInvariant.hammingDist
  exact Fintype.sum_equiv (Fintype.equivFin I).symm _ _ (fun i => rfl)

variable {J : Type*} [Fintype J]

theorem packedScalarValues_eq (x y : J → I → Bool) (a : J → ℝ) (p : ℝ) :
    Summing.scalarValues (pack I ∘ x) (pack I ∘ y) a p id =
      ordinaryScalarValues a p x y := by
  unfold Summing.scalarValues ordinaryScalarValues
  ext r
  constructor
  · rintro ⟨g,rfl⟩
    refine ⟨⟨g.val ∘ pack I, ?_⟩,rfl⟩
    intro x y
    simpa only [Function.comp_apply,Real.dist_eq,NNReal.coe_one,one_mul,pack_dist] using
      g.property.dist_le_mul (pack I x) (pack I y)
  · rintro ⟨g,rfl⟩
    let f : {f : Cube (Fin (Fintype.card I)) → ℝ // LipschitzWith 1 f} :=
      ⟨g.val ∘ (pack I).symm,LipschitzWith.of_dist_le_mul (fun x y => by
        simp only [Function.comp_apply,Real.dist_eq,NNReal.coe_one,one_mul]
        have h := g.property ((pack I).symm x) ((pack I).symm y)
        rwa [← pack_dist,Equiv.apply_symm_apply,Equiv.apply_symm_apply] at h)⟩
    refine ⟨f,?_⟩
    simp only [id, poweredScalarSum,Function.comp_apply,f,Equiv.symm_apply_apply]

theorem packedDenominator_eq (x y : J → I → Bool) (a : J → ℝ) (p : ℝ) :
    Summing.poweredDenominator (pack I ∘ x) (pack I ∘ y) a p = ordinaryWeakDenominator a p x y := by
  unfold Summing.poweredDenominator ordinaryWeakDenominator
  rw [packedScalarValues_eq]

variable {H Y : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

def CubeTests (H : Type*) [NormedAddCommGroup H] :=
  Σ n : ℕ, {A : Cube (Fin n) → H // LipschitzWith 1 A}

def cubeTestValue (T : H → Y) (p : ℝ) (q : CubeTests H) : ENNReal :=
  piLExtended (T ∘ q.2.val) p

def cubeTestSup (T : H → Y) (p : ℝ) : ENNReal :=
  ⨆ q : CubeTests H, cubeTestValue T p q

omit [NormedSpace ℝ H] [NormedSpace ℝ Y] in
theorem cubeTestSup_le_piLExtended (T : H → Y) (p : ℝ) (hp : 0 < p) :
    cubeTestSup T p ≤ piLExtended T p := by
  exact iSup_le fun q => piLExtended_precompose T q.2.val q.2.property p hp

/-- A common bound on the genuine extended norm of all ordinary metric
cubes supplies the finite powered tests for every coordinate set. -/
theorem ordinaryCubePoweredBound_of_cubeTestSup_le (U : H →ₗ[ℝ] Y) (p C : ℝ)
    (hp : 0 < p) (hC : 0 ≤ C)
    (hsup : cubeTestSup U p ≤ ENNReal.ofReal C) (k : ℕ) :
    OrdinaryCubePoweredBound (Fin k) U p (C^p) := by
  intro I inst B hB a ha x y
  let P := pack I
  let A : Cube (Fin (Fintype.card I)) → H := B ∘ P.symm
  have hA : LipschitzWith 1 A := by
    apply LipschitzWith.of_dist_le_mul
    intro u v
    simp only [A,Function.comp_apply,dist_eq_norm,NNReal.coe_one,one_mul]
    have h := hB (P.symm u) (P.symm v)
    simpa only [← pack_dist (P.symm u) (P.symm v),P,Equiv.apply_symm_apply] using h
  have hval : piLExtended (U ∘ A) p ≤ cubeTestSup U p :=
    le_iSup (cubeTestValue U p) ⟨Fintype.card I,⟨A,hA⟩⟩
  have hS := (piLExtended_le_iff_admissible (U ∘ A) p C hp hC).mp (hval.trans hsup)
  have hpow := (admissible_iff_powered_rpow _ _ _ hp hC).mp hS
  have H := hpow k (P ∘ x) (P ∘ y) a ha
  change poweredNumerator (U ∘ A) (P ∘ x) (P ∘ y) a p ≤ C^p*poweredDenominator (P ∘ x) (P ∘ y) a p at H
  rw [packedDenominator_eq] at H
  simpa only [poweredNumerator,Function.comp_apply,A,Equiv.symm_apply_apply,dist_eq_norm] using H

end FarmerJohnson.OrdinaryMetricCube
end

#print axioms FarmerJohnson.OrdinaryMetricCube.embedding_injective
#print axioms FarmerJohnson.OrdinaryMetricCube.cube_dist
#print axioms FarmerJohnson.OrdinaryMetricCube.embedding_isometry
#print axioms FarmerJohnson.OrdinaryMetricCube.pack_dist
#print axioms FarmerJohnson.OrdinaryMetricCube.packedScalarValues_eq
#print axioms FarmerJohnson.OrdinaryMetricCube.cubeTestSup_le_piLExtended
#print axioms FarmerJohnson.OrdinaryMetricCube.ordinaryCubePoweredBound_of_cubeTestSup_le
