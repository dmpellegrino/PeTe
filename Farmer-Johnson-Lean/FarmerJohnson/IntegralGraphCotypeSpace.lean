import FarmerJohnson.IntegralGraphCotype
open scoped BigOperators
namespace FarmerJohnson.IntegralBlock
open Rademacher
noncomputable section
variable {S : Type*} [Fintype S] {d n : ℕ}

theorem graphVector_surjective (v : S → Fin d → ℝ) (δ : ℝ) :
    Function.Surjective (graphVector v δ) := by
  intro z
  rcases z.property with ⟨u, hu⟩
  exact ⟨u, Subtype.ext hu⟩

theorem graphVector_signed (v : S → Fin d → ℝ) (δ : ℝ)
    (u : Fin n → S → ℝ) (r : Fin n → Bool) :
    graphVector v δ (fun s => signedSum (fun i => u i s) r) =
       ∑ i, sign (r i) • graphVector v δ (u i) := by
  apply Subtype.ext
  change graphLinear v δ (fun s => signedSum (fun i => u i s) r) =
    (∑ i, sign (r i) • graphVector v δ (u i)).val
  have h : (fun s => signedSum (fun i => u i s) r) = ∑ i, sign (r i) • u i := by
    funext s
    simp [signedSum, Finset.sum_apply]
  rw [h, map_sum]
  simp only [map_smul]
  simp [Submodule.coe_sum, graphVector]

theorem graph_space_cotype_first (v : S → Fin d → ℝ) (δ : ℝ) (hδ : 0 ≤ δ)
    (x : Fin n → GraphTarget v δ) :
    Real.sqrt (∑ i, ‖x i‖^2) ≤
      6 * (((2:ℝ)^n)⁻¹ *
        ∑ r : Fin n → Bool, ‖∑ i, sign (r i) • x i‖) := by
  choose u hu using fun i => graphVector_surjective v δ (x i)
  have h := graph_cotype_first v δ hδ u
  simp_rw [graphVector_signed, hu] at h
  exact h

end
end FarmerJohnson.IntegralBlock
#print axioms FarmerJohnson.IntegralBlock.graphVector_surjective
#print axioms FarmerJohnson.IntegralBlock.graphVector_signed
#print axioms FarmerJohnson.IntegralBlock.graph_space_cotype_first
