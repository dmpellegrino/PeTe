import FarmerJohnson.IntegralBlockModel
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

open scoped BigOperators
namespace FarmerJohnson.IntegralBlock
noncomputable section
variable {S : Type*} [Fintype S] {d : ℕ}

/-- The actual target is the graph of the weighted coefficient map and Q,
not the full ambient product. -/
def graphLinear (v : S → Fin d → ℝ) (δ : ℝ) : (S → ℝ) →ₗ[ℝ] BlockTarget S d where
  toFun u := ((WithLp.equiv 1 (S → ℝ)).symm (fun s => δ/2 * u s),
    (WithLp.equiv 2 (Fin d → ℝ)).symm (fun i => ∑ s, u s * v s i))
  map_add' u w := by
    ext j <;> simp [mul_add, add_mul, Finset.sum_add_distrib]
  map_smul' c u := by
    ext j <;> simp [mul_assoc, mul_left_comm, Finset.mul_sum]

abbrev GraphTarget (v : S → Fin d → ℝ) (δ : ℝ) :=
  LinearMap.range (graphLinear v δ)

def graphVector (v : S → Fin d → ℝ) (δ : ℝ) (u : S → ℝ) : GraphTarget v δ :=
  ⟨graphLinear v δ u, ⟨u,rfl⟩⟩

theorem graphLinear_injective (v : S → Fin d → ℝ) (δ : ℝ) (hδ : 0 < δ) :
    Function.Injective (graphLinear v δ) := by
  intro u w h
  funext s
  have hh := congrArg (fun z : BlockTarget S d => z.1 s) h
  change δ/2 * u s = δ/2 * w s at hh
  exact mul_left_cancel₀ (by positivity : δ/2 ≠ 0) hh

theorem graphVector_norm (v : S → Fin d → ℝ) (δ : ℝ) (hδ : 0 ≤ δ)
    (u : S → ℝ) :
    ‖graphVector v δ u‖ =
      max ((δ/2)*∑ s, |u s|) (Real.sqrt (∑ i, (∑ s, u s * v s i)^2)) := by
  change ‖graphLinear v δ u‖ = _
  rw [Prod.norm_def, PiLp.norm_eq_of_L1, PiLp.norm_eq_of_L2]
  change max (∑ s, |δ/2 * u s|) (Real.sqrt (∑ i, |∑ s, u s * v s i|^2)) = _
  simp_rw [sq_abs, abs_mul, abs_of_nonneg (show 0 ≤ δ/2 by positivity)]
  rw [Finset.mul_sum]

variable [DecidableEq S]
theorem graphVector_single (v : S → Fin d → ℝ) (δ : ℝ) (x : S) :
    (graphVector v δ (Pi.single x 1)).val = blockMap v δ x := by
  ext j <;> simp [graphVector,graphLinear,blockMap,Pi.single_apply, mul_ite]

def graphBlockMap (v : S → Fin d → ℝ) (δ : ℝ) (x : S) : GraphTarget v δ :=
  graphVector v δ (Pi.single x 1)

theorem graphBlockMap_dist (v : S → Fin d → ℝ) (δ : ℝ) (hδ : 0 ≤ δ)
    (x y : S) (hxy : x ≠ y) :
    dist (graphBlockMap v δ x) (graphBlockMap v δ y) =
      max δ (Real.sqrt (∑ i, (v x i-v y i)^2)) := by
  change dist (graphVector v δ (Pi.single x 1)).val (graphVector v δ (Pi.single y 1)).val = _
  rw [graphVector_single,graphVector_single]
  exact blockMap_dist v δ hδ x y hxy

theorem graph_block_upper (v : S → Fin d → ℝ) (δ : ℝ) (hδ : 0 ≤ δ)
    (hinj : Function.Injective v)
    (hsep : ∀ x y : S, x ≠ y → δ ≤ ∑ i, |v x i-v y i|) :
    letI : MetricSpace S := MetricSpace.induced (signEmbedding ∘ v)
      ((signEmbedding_injective d).comp hinj) inferInstance
    Summing.piLExtended (graphBlockMap v δ) 1 ≤ ENNReal.ofReal 4 := by
  letI : MetricSpace S := MetricSpace.induced (signEmbedding ∘ v)
    ((signEmbedding_injective d).comp hinj) inferInstance
  have hd (x y : S) : dist x y = ∑ i, |v x i-v y i| :=
    signEmbedding_dist (v x) (v y)
  exact finite_block_summing v δ hδ hd
    (fun x y h => (hd x y).symm ▸ hsep x y h)
    (graphBlockMap v δ) (fun x y h => (graphBlockMap_dist v δ hδ x y h).le)

end
end FarmerJohnson.IntegralBlock

#print axioms FarmerJohnson.IntegralBlock.graphLinear_injective
#print axioms FarmerJohnson.IntegralBlock.graphVector_norm
#print axioms FarmerJohnson.IntegralBlock.graphVector_single
#print axioms FarmerJohnson.IntegralBlock.graphBlockMap_dist
#print axioms FarmerJohnson.IntegralBlock.graph_block_upper
