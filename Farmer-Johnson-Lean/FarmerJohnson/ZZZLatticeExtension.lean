import FarmerJohnson.ZZLatticeCoordinates

/-! Coordinatewise McShane extension through possibly degenerate weighted Hamming
distances, as in the lattice lift. -/
noncomputable section
open scoped BigOperators

namespace FarmerJohnson.LatticeExtension
open LatticeCycle LatticeCosets LatticeTransport LatticeCoordinates

variable {ι κ : Type*} [Fintype ι]
variable (L : ℕ) [NeZero (2*L)]

omit [NeZero (2*L)] in
theorem weightedDist_self (w : ι → ℝ) (u : BlockCube L ι) :
    weightedDist L w u u = 0 := by
  simp [weightedDist, CubeInvariant.hammingDist]

omit [NeZero (2*L)] in
theorem weightedDist_comm (w : ι → ℝ) (u v : BlockCube L ι) :
    weightedDist L w u v = weightedDist L w v u := by
  unfold weightedDist
  apply Finset.sum_congr rfl
  intro i hi
  rw [hammingDist_comm]

omit [NeZero (2*L)] in
theorem weightedDist_nonneg (w : ι → ℝ) (hw : ∀ k, 0≤w k) (u v : BlockCube L ι) :
    0 ≤ weightedDist L w u v := by
  unfold weightedDist CubeInvariant.hammingDist
  apply Finset.sum_nonneg
  intro i hi
  apply mul_nonneg (hw i)
  apply Finset.sum_nonneg
  intro j hj
  split_ifs <;> norm_num

omit [NeZero (2*L)] in
theorem weightedDist_triangle (w : ι → ℝ) (hw : ∀ k, 0≤w k) (u v z : BlockCube L ι) :
    weightedDist L w u z ≤ weightedDist L w u v + weightedDist L w v z := by
  unfold weightedDist
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro k hk
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (hamming_triangle _ _ _) (hw k)

def coordWeights (v : ι → κ → ℤ) (j : κ) (i : ι) : ℝ := ((v i j).natAbs:ℝ)

def coordExtend (v : ι → κ → ℤ) (j : κ) (z : BlockCube L ι) : ℝ :=
  ⨅ u : Torus L ι, coordValue L v u j +
    weightedDist L (coordWeights v j) z (torusEmbed L u)

theorem coordExtend_bdd (v : ι → κ → ℤ) (j : κ) (z : BlockCube L ι) :
    BddBelow (Set.range fun u : Torus L ι => coordValue L v u j +
      weightedDist L (coordWeights v j) z (torusEmbed L u)) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨u,rfl⟩
  apply add_nonneg
  · unfold coordValue
    exact cycleNorm_nonneg L _
  · apply weightedDist_nonneg
    intro k
    unfold coordWeights
    positivity

theorem coordExtend_eq (v : ι → κ → ℤ) (j : κ) (u : Torus L ι) :
    coordExtend L v j (torusEmbed L u) = coordValue L v u j := by
  apply le_antisymm
  · have h := ciInf_le (coordExtend_bdd L v j (torusEmbed L u)) u
    simp only [weightedDist_self, add_zero] at h
    exact h
  · apply le_ciInf
    intro t
    have h := (abs_le.mp (coordValue_bound L v u t j)).2
    change coordValue L v u j - coordValue L v t j ≤
      weightedDist L (coordWeights v j) (torusEmbed L u) (torusEmbed L t) at h
    linarith

theorem coordExtend_one_side (v : ι → κ → ℤ) (j : κ) (z z' : BlockCube L ι) :
    coordExtend L v j z ≤ coordExtend L v j z' + weightedDist L (coordWeights v j) z z' := by
  have hh : coordExtend L v j z - weightedDist L (coordWeights v j) z z' ≤
      coordExtend L v j z' := by
    apply le_ciInf
    intro u
    have h := ciInf_le (coordExtend_bdd L v j z) u
    change coordExtend L v j z ≤ coordValue L v u j +
      weightedDist L (coordWeights v j) z (torusEmbed L u) at h
    have ht := weightedDist_triangle L (coordWeights v j) (fun k => by unfold coordWeights; positivity)
      z z' (torusEmbed L u)
    linarith
  linarith

/-- This is the coordinatewise Lipschitz estimate on the entire block cube,
including zero-weight pseudometric directions. -/
theorem coordExtend_bound (v : ι → κ → ℤ) (j : κ) (z z' : BlockCube L ι) :
    |coordExtend L v j z - coordExtend L v j z'| ≤ weightedDist L (coordWeights v j) z z' := by
  apply abs_le.mpr
  constructor
  · have h := coordExtend_one_side L v j z' z
    rw [weightedDist_comm L (coordWeights v j) z' z] at h
    linarith
  · linarith [coordExtend_one_side L v j z z']

/-- The extension takes the prescribed lattice coordinate on every coset fiber. -/
theorem coordExtend_fiber (v : ι → κ → ℤ) (x : κ → ℕ) (hx : ∀ j, x j≤L)
    (u : Fiber (fun k j => (v k j : ZMod (2*L))) (fun j => (x j : ZMod (2*L)))) (j : κ) :
    coordExtend L v j (torusEmbed L u.val) = x j := by
  rw [coordExtend_eq, coordValue, u.property, cycleNorm_natCast L (x j) (hx j)]

end FarmerJohnson.LatticeExtension

#print axioms FarmerJohnson.LatticeExtension.weightedDist_triangle
#print axioms FarmerJohnson.LatticeExtension.coordExtend_eq
#print axioms FarmerJohnson.LatticeExtension.coordExtend_bound
#print axioms FarmerJohnson.LatticeExtension.coordExtend_fiber
