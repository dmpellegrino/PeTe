import FarmerJohnson.IntegralSphereNet
import FarmerJohnson.IntegralGlobalCotype
open scoped BigOperators NNReal
namespace FarmerJohnson.IntegralBlock
noncomputable section
variable {S : Type*} [Fintype S] {d : ℕ}

def graphQ (v : S → Fin d → ℝ) (δ : ℝ) (z : GraphTarget v δ) : L2Vec d :=
  z.val.2

theorem graphQ_contraction (v : S → Fin d → ℝ) (δ : ℝ) :
    LipschitzWith 1 (graphQ v δ) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [NNReal.coe_one,one_mul]
  change dist x.val.2 y.val.2 ≤ dist x.val y.val
  rw [Prod.dist_eq]
  exact le_max_right _ _

variable [DecidableEq S]

theorem graphQ_block (v : S → Fin d → ℝ) (δ : ℝ) (s : S) :
    graphQ v δ (graphBlockMap v δ s) = (WithLp.equiv 2 (Fin d → ℝ)).symm (v s) := by
  unfold graphQ graphBlockMap
  rw [graphVector_single]
  rfl

theorem graph_sphere_approximation
    (v : S → Fin d → ℝ) (δ ε : ℝ) (L : ℝ≥0)
    (F H : ((Fin d → Bool) → ℝ) → GraphTarget v δ)
    (hF : LipschitzWith L F)
    (hext : ∀ s, F (signEmbedding (v s)) = graphBlockMap v δ s)
    (herr : ∀ z, dist (H z) (F z) ≤ ε)
    (x : L1Vec d) (s : S)
    (hnet : ∑ i, |x i-v s i| ≤ δ) :
    dist (graphQ v δ (H (signEmbedding x))) (oneToTwo d x) ≤ (L+1:ℝ)*δ+ε := by
  let y : L1Vec d := (WithLp.equiv 1 (Fin d → ℝ)).symm (v s)
  have hdist : dist x y ≤ δ := by
    rw [PiLp.dist_eq_of_L1]
    change (∑ i, |x i - v s i|) ≤ δ
    exact hnet
  have h1 : dist (graphQ v δ (H (signEmbedding x))) (graphQ v δ (F (signEmbedding x))) ≤ ε := by
    have hh := (graphQ_contraction v δ).dist_le_mul (H (signEmbedding x)) (F (signEmbedding x))
    simp only [NNReal.coe_one,one_mul] at hh
    exact hh.trans (herr _)
  have h2 : dist (graphQ v δ (F (signEmbedding x))) (graphQ v δ (F (signEmbedding (v s)))) ≤ (L:ℝ)*δ := by
    have hQ := (graphQ_contraction v δ).dist_le_mul (F (signEmbedding x)) (F (signEmbedding (v s)))
    simp only [NNReal.coe_one, one_mul] at hQ
    apply hQ.trans
    apply (hF.dist_le_mul _ _).trans
    rw [signEmbedding_dist]
    exact mul_le_mul_of_nonneg_left hnet L.coe_nonneg
  have h3 : dist (graphQ v δ (F (signEmbedding (v s)))) (oneToTwo d x) ≤ δ := by
    rw [hext,graphQ_block]
    change dist (oneToTwo d y) (oneToTwo d x) ≤ δ
    rw [dist_comm]
    exact (l2_distance_le_l1 x y).trans hdist
  have ht1 := dist_triangle (graphQ v δ (H (signEmbedding x))) (graphQ v δ (F (signEmbedding x))) (oneToTwo d x)
  have ht2 := dist_triangle (graphQ v δ (F (signEmbedding x))) (graphQ v δ (F (signEmbedding (v s)))) (oneToTwo d x)
  linarith
end
end FarmerJohnson.IntegralBlock
#print axioms FarmerJohnson.IntegralBlock.graphQ_contraction
#print axioms FarmerJohnson.IntegralBlock.graphQ_block
#print axioms FarmerJohnson.IntegralBlock.graph_sphere_approximation
