import FarmerJohnson.IntegralSphereApproximation
open scoped BigOperators NNReal
namespace FarmerJohnson.IntegralBlock
noncomputable section

theorem graph_net_block (d : ℕ) (s : Finset (L1Vec d)) (δ : ℝ) (hδ : 0 ≤ δ)
    (hsep : ∀ x ∈ s, ∀ y ∈ s, x ≠ y → δ ≤ dist x y) :
    let v : s → Fin d → ℝ := fun x i => x.val i
    LipschitzWith 1 (graphBlockMap v δ) ∧
      Summing.piLExtended (graphBlockMap v δ) 1 ≤ ENNReal.ofReal 4 := by
  classical
  let v : s → Fin d → ℝ := fun x i => x.val i
  have hd (x y : s) : dist x y = ∑ i, |v x i-v y i| := by
    rw [Subtype.dist_eq,PiLp.dist_eq_of_L1]
    rfl
  have hs (x y : s) (hne : x ≠ y) : δ ≤ dist x y :=
    hsep x.val x.property y.val y.property (fun h => hne (Subtype.ext h))
  have hc : LipschitzWith 1 (graphBlockMap v δ) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    simp only [NNReal.coe_one,one_mul]
    by_cases hxy : x=y
    · simp [hxy]
    · rw [graphBlockMap_dist v δ hδ x y hxy]
      apply max_le (hs x y hxy)
      have h := l2_distance_le_l1 x.val y.val
      rw [PiLp.dist_eq_of_L2] at h
      simpa only [Real.dist_eq,sq_abs,Subtype.dist_eq] using h
  refine ⟨hc,?_⟩
  exact finite_block_summing v δ hδ hd hs (graphBlockMap v δ)
    (fun x y h => (graphBlockMap_dist v δ hδ x y h).le)

theorem exists_graph_net_block (d : ℕ) (δ : ℝ) (hδ : 0 < δ) :
    ∃ s : Finset (L1Vec d),
      (∀ x ∈ s, ‖oneToTwo d x‖=1) ∧
      (∀ x ∈ s, ∀ y ∈ s, x≠y → δ≤dist x y) ∧
      (∀ x : L1Vec d, ‖oneToTwo d x‖=1 → ∃ y ∈ s, dist x y < δ) ∧
      (let v : s → Fin d → ℝ := fun x i => x.val i
       LipschitzWith 1 (graphBlockMap v δ) ∧
       Summing.piLExtended (graphBlockMap v δ) 1 ≤ ENNReal.ofReal 4) := by
  obtain ⟨s,hs,hsep,hcov⟩ := euclidean_sphere_net d δ hδ
  exact ⟨s,hs,hsep,hcov,graph_net_block d s δ hδ.le hsep⟩
end
end FarmerJohnson.IntegralBlock
#print axioms FarmerJohnson.IntegralBlock.graph_net_block
#print axioms FarmerJohnson.IntegralBlock.exists_graph_net_block
