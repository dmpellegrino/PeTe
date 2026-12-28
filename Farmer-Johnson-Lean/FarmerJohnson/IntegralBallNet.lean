import FarmerJohnson.IntegralNetBlock
/-! A variant using a finite net of the closed Euclidean unit ball.
All vectors still have Euclidean norm at most one, sufficient for the
finite Grothendieck trace estimate. -/
open scoped BigOperators
namespace FarmerJohnson.IntegralBlock
noncomputable section

theorem euclidean_ball_net (d : ℕ) (δ : ℝ) (hδ : 0 < δ) :
    ∃ s : Finset (L1Vec d),
      (∀ x ∈ s, ‖oneToTwo d x‖ ≤ 1) ∧
      (∀ x ∈ s, ∀ y ∈ s, x ≠ y → δ ≤ dist x y) ∧
      ∀ x : L1Vec d, ‖oneToTwo d x‖ ≤ 1 → ∃ y ∈ s, dist x y < δ := by
  let A : Set (L1Vec d) := (oneToTwo d).symm '' Metric.closedBall (0 : L2Vec d) 1
  have hA : IsCompact A :=
    (isCompact_closedBall (0 : L2Vec d) 1).image
      (oneToTwo d).symm.toLinearMap.continuous_of_finiteDimensional
  have hmem (x : L1Vec d) : x ∈ A ↔ ‖oneToTwo d x‖ ≤ 1 := by
    constructor
    · rintro ⟨y,hy,rfl⟩
      simpa [Metric.mem_closedBall,dist_zero_right] using hy
    · intro hx
      exact ⟨oneToTwo d x, by simpa [Metric.mem_closedBall,dist_zero_right] using hx,
        (oneToTwo d).symm_apply_apply x⟩
  obtain ⟨s,hs,hsep,hcov⟩ := compact_separated_net A hA δ hδ
  exact ⟨s,fun x hx => (hmem x).1 (hs hx),hsep,fun x hx => hcov x ((hmem x).2 hx)⟩

theorem exists_graph_ball_net_block (d : ℕ) (δ : ℝ) (hδ : 0 < δ) :
    ∃ s : Finset (L1Vec d),
      (∀ x ∈ s, ‖oneToTwo d x‖ ≤ 1) ∧
      (∀ x ∈ s, ∀ y ∈ s, x≠y → δ≤dist x y) ∧
      (∀ x : L1Vec d, ‖oneToTwo d x‖≤1 → ∃ y ∈ s, dist x y < δ) ∧
      (let v : s → Fin d → ℝ := fun x i => x.val i
       LipschitzWith 1 (graphBlockMap v δ) ∧
       Summing.piLExtended (graphBlockMap v δ) 1 ≤ ENNReal.ofReal 4) := by
  obtain ⟨s,hs,hsep,hcov⟩ := euclidean_ball_net d δ hδ
  exact ⟨s,hs,hsep,hcov,graph_net_block d s δ hδ.le hsep⟩

end
end FarmerJohnson.IntegralBlock
#print axioms FarmerJohnson.IntegralBlock.euclidean_ball_net
#print axioms FarmerJohnson.IntegralBlock.exists_graph_ball_net_block
