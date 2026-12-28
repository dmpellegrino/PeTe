import FarmerJohnson.ZZZZZZZLatticeSampling
import FarmerJohnson.ZZZZZWeightedCubeMetricBridge

/-! An ordinary Hamming cube bound now passes through the weighted
block sampling construction to every finite lower-half integer lattice. -/
noncomputable section
open scoped BigOperators ENNReal
open Filter Topology

namespace FarmerJohnson.LatticeSampling
open LatticeCycle LatticeCosets LatticeTransport LatticeVector LatticeLift
open WeightedInterpolation

variable {α κ : Type*} [Fintype α] [Fintype κ] [DecidableEq κ] [Nonempty κ]
variable (x : α → κ → ℕ) (L : ℕ) [NeZero (2*L)]
variable (q : ℝ≥0∞) [Fact (1≤q)]
variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]

omit [Nonempty κ] [NeZero (2*L)] in
theorem averageMap_linear_comp {m : ℕ} (U : Vec q κ →L[ℝ] Z) :
    Sampling.averageMap (m := m) (U ∘ bmap x L q) =
      U ∘ Sampling.averageMap (m := m) (bmap x L q) := by
  funext u
  simp [Sampling.averageMap, Function.comp_apply, map_sum]

/-- Every ordinary cube bound for U controls its restrictions to all
finite integer-point sets in the ℓq geometry (without a sampling loss). -/
theorem lattice_admissible_of_ordinary_cube_bound
    (U : Vec q κ →L[ℝ] Z) (hx : ∀ a j, x a j≤L)
    (p C : ℝ) (hp : 1≤p) (hC : 0≤C)
    (hOrd : ∀ k : ℕ, OrdinaryCubePoweredBound (Fin k) U.toLinearMap p (C^p)) :
    Summing.Admissible (U ∘ target x q) p C := by
  apply Sampling.sampling_average_admissible_frequently _ _ (μ x L q) (μ_nonneg x L q)
    (μ_sum_one x L q) (fun a w hw => congrArg U (μ_fiber x L q hx a w hw))
    (∑ k, weights q (columns x) k * (L:ℝ)) _ (cube_diameter_bound x L q)
    (μ_coupled x L q) p C hp hC
  · apply Filter.Eventually.frequently
    apply Filter.Eventually.of_forall
    intro n
    change Summing.Admissible (Sampling.averageMap (m := n+1) (U ∘ bmap x L q)) p C
    rw [averageMap_linear_comp]
    exact Sampling.sampleTuple_weightedCube_admissible U.toLinearMap p C (by linarith) hC hOrd
      (bmap x L q) (bmap_lipschitz x L q)
  · exact Finset.sum_nonneg fun k _ => mul_nonneg (basis_weight_pos x q k).le (by positivity)

end FarmerJohnson.LatticeSampling

#print axioms FarmerJohnson.LatticeSampling.averageMap_linear_comp
#print axioms FarmerJohnson.LatticeSampling.lattice_admissible_of_ordinary_cube_bound
