import FarmerJohnson.IntegralNetBlock
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Basic

/-! Exact pointwise normal flux from sphere approximation. -/
open scoped BigOperators RealInnerProductSpace NNReal
namespace FarmerJohnson.IntegralBlock
noncomputable section
variable {d : ℕ}

theorem unit_sphere_flux_lower (x y : L2Vec d) (e : ℝ)
    (hx : ‖x‖ = 1) (hxy : dist y x ≤ e) :
    1-e ≤ ⟪y,x⟫ := by
  have h := real_inner_le_norm (x-y) x
  rw [inner_sub_left, real_inner_self_eq_norm_sq, hx, one_pow, mul_one] at h
  rw [dist_eq_norm] at hxy
  have h' : ‖x-y‖ ≤ e := by rwa [norm_sub_rev]
  linarith

theorem graph_sphere_flux_lower
    {S : Type*} [Fintype S] [DecidableEq S]
    (v : S → Fin d → ℝ) (δ ε : ℝ) (L : ℝ≥0)
    (F H : ((Fin d → Bool) → ℝ) → GraphTarget v δ)
    (hF : LipschitzWith L F)
    (hext : ∀ s, F (signEmbedding (v s)) = graphBlockMap v δ s)
    (herr : ∀ z, dist (H z) (F z) ≤ ε)
    (x : L1Vec d) (hx : ‖oneToTwo d x‖ = 1)
    (s : S) (hnet : ∑ i, |x i-v s i| ≤ δ) :
    1-((L+1:ℝ)*δ+ε) ≤ ⟪graphQ v δ (H (signEmbedding x)),oneToTwo d x⟫ := by
  exact unit_sphere_flux_lower _ _ _ hx
    (graph_sphere_approximation v δ ε L F H hF hext herr x s hnet)
end
end FarmerJohnson.IntegralBlock
#print axioms FarmerJohnson.IntegralBlock.unit_sphere_flux_lower
#print axioms FarmerJohnson.IntegralBlock.graph_sphere_flux_lower
