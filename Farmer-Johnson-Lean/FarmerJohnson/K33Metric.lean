import FarmerJohnson.K33Definitions
import Mathlib.Topology.MetricSpace.Lipschitz

/-! A concrete six-element metric type for the K_{3,3} distance. The
Finite index tests coincide with scalar Lipschitz contractions on this
type, and centering at the designated vertex leaves every test unchanged. -/

namespace FarmerJohnson.K33

structure Vertex where
  idx : Fin 6
deriving DecidableEq

def vertexEquiv : Vertex ≃ Fin 6 where
  toFun := Vertex.idx
  invFun := Vertex.mk
  left_inv := by intro v; cases v; rfl
  right_inv := by intro i; rfl

instance : Fintype Vertex := Fintype.ofEquiv (Fin 6) vertexEquiv.symm

noncomputable instance : MetricSpace Vertex where
  dist x y := (graphDist x.idx y.idx : ℝ)
  dist_self x := by simp [graphDist]
  dist_comm x y := by rw [graphDist_symm]
  dist_triangle x y z := by
    exact_mod_cast graphDist_triangle x.idx y.idx z.idx
  eq_of_dist_eq_zero := by
    intro x y h
    have hz : graphDist x.idx y.idx = 0 := by exact_mod_cast h
    exact vertexEquiv.injective ((graphDist_zero_iff x.idx y.idx).mp hz)

theorem vertex_card : Fintype.card Vertex = 6 := by
  simpa using Fintype.card_congr vertexEquiv

theorem vertex_dist (x y : Vertex) : dist x y = (graphDist x.idx y.idx : ℝ) := rfl

theorem scalarContraction_iff_lipschitz (g : Fin 6 → ℝ) :
    ScalarContraction g ↔ LipschitzWith 1 (fun x : Vertex => g x.idx) := by
  rw [lipschitzWith_iff_dist_le_mul]
  constructor
  · intro h x y
    simpa only [Real.dist_eq, vertex_dist, NNReal.coe_one, one_mul] using h x.idx y.idx
  · intro h i j
    simpa only [Real.dist_eq, vertex_dist, NNReal.coe_one, one_mul] using
      h (Vertex.mk i) (Vertex.mk j)

def normalizeScalar (g : Fin 6 → ℝ) : Fin 6 → ℝ := fun i => g i - g 0

theorem normalizeScalar_zero (g : Fin 6 → ℝ) : normalizeScalar g 0 = 0 := by
  simp [normalizeScalar]

theorem normalizeScalar_difference (g : Fin 6 → ℝ) (i j : Fin 6) :
    normalizeScalar g i - normalizeScalar g j = g i - g j := by
  unfold normalizeScalar
  ring

theorem normalizeScalar_contraction (g : Fin 6 → ℝ) (hg : ScalarContraction g) :
    ScalarContraction (normalizeScalar g) := by
  intro i j
  rw [normalizeScalar_difference]
  exact hg i j

theorem scalarSum_normalize (w : Fin 6 → Fin 6 → ℝ) (p : ℝ) (g : Fin 6 → ℝ) :
    scalarSum w p (normalizeScalar g) = scalarSum w p g := by
  unfold scalarSum
  simp only [normalizeScalar_difference]

def centeredScalarValues (w : Fin 6 → Fin 6 → ℝ) (p : ℝ) : Set ℝ :=
  Set.range (fun g : {g : Fin 6 → ℝ // ScalarContraction g ∧ g 0 = 0} =>
    scalarSum w p g.val)

theorem centeredScalarValues_eq (w : Fin 6 → Fin 6 → ℝ) (p : ℝ) :
    centeredScalarValues w p = scalarValues w p := by
  ext r
  constructor
  · rintro ⟨g, rfl⟩
    exact ⟨⟨g.val, g.property.1⟩, rfl⟩
  · rintro ⟨g, rfl⟩
    exact ⟨⟨normalizeScalar g.val, normalizeScalar_contraction g.val g.property,
        normalizeScalar_zero g.val⟩, scalarSum_normalize w p g.val⟩

end FarmerJohnson.K33

#print axioms FarmerJohnson.K33.vertex_card
#print axioms FarmerJohnson.K33.vertex_dist
#print axioms FarmerJohnson.K33.scalarContraction_iff_lipschitz
#print axioms FarmerJohnson.K33.normalizeScalar_zero
#print axioms FarmerJohnson.K33.normalizeScalar_difference
#print axioms FarmerJohnson.K33.normalizeScalar_contraction
#print axioms FarmerJohnson.K33.scalarSum_normalize
#print axioms FarmerJohnson.K33.centeredScalarValues_eq
