import FarmerJohnson.IntegralBallNet
import FarmerJohnson.ZZIntegralTrace128

/-! Uniform approximation on the Euclidean ball for a net extension,
including the actual linear embeddings and projections from the trace proof. -/
open scoped BigOperators NNReal
namespace FarmerJohnson.IntegralBlock
noncomputable section
variable {d : ℕ} {S : Type*} [Fintype S] [DecidableEq S]

theorem graph_ball_uniform_approximation (v : S → Fin d → ℝ) (δ ε : ℝ)
    (L : ℝ≥0) (F H : ((Fin d → Bool) → ℝ) → GraphTarget v δ)
    (hF : LipschitzWith L F)
    (hext : ∀ s, F (signEmbedding (v s)) = graphBlockMap v δ s)
    (herr : ∀ z, dist (H z) (F z) ≤ ε)
    (hcover : ∀ x : L1Vec d, ‖oneToTwo d x‖ ≤ 1 →
      ∃ s, (∑ i, |x i-v s i|) ≤ δ) (x : L2Vec d) (hx : ‖x‖ ≤ 1) :
    dist (graphQ v δ (H (signRCLM d x))) x ≤ (L+1:ℝ)*δ+ε := by
  let y := (oneToTwo d).symm x
  have hy : oneToTwo d y = x := (oneToTwo d).apply_symm_apply _
  obtain ⟨s,hs⟩ := hcover y (by rwa [hy])
  have h := graph_sphere_approximation v δ ε L F H hF hext herr y s hs
  rw [hy] at h
  have he : signEmbedding (fun i => y i) = signRCLM d x := by
    rw [signRCLM_eq_embedding]
    rfl
  change dist (graphQ v δ (H (signEmbedding (fun i => y i)))) x ≤ _ at h
  rwa [he] at h

end
end FarmerJohnson.IntegralBlock
#print axioms FarmerJohnson.IntegralBlock.graph_ball_uniform_approximation
