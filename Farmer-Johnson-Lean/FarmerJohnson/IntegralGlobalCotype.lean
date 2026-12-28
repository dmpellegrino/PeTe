import FarmerJohnson.IntegralCotypeDirectSum
set_option synthInstance.maxHeartbeats 120000
set_option maxHeartbeats 1000000
open scoped BigOperators ENNReal
namespace FarmerJohnson.IntegralBlock
open Rademacher
noncomputable section
variable {J : Type*} (S : J → Type*) [∀ j, Fintype (S j)]
    (d : J → ℕ) (v : ∀ j, S j → Fin (d j) → ℝ) (δ : J → ℝ)

/-- The actual ℓ₂ direct sum of all the finite graph target spaces has
uniform Rademacher cotype two constant at most six. -/
theorem global_graph_cotype (hδ : ∀ j, 0 ≤ δ j) {n : ℕ}
    (x : Fin n → lp (fun j => GraphTarget (v j) (δ j)) 2) :
    ∑ i, ‖x i‖^2 ≤ 36 * (((2:ℝ)^n)⁻¹ *
      ∑ r : Fin n → Bool, ‖∑ i, sign (r i) • x i‖^2) := by
  have h : ∀ j, (∑ i, ‖x i j‖^2) ≤ (6:ℝ)^2 * (((2:ℝ)^n)⁻¹ *
      ∑ r : Fin n → Bool, ‖∑ i, sign (r i) • x i j‖^2) := by
    intro j
    exact cotype_second_of_first 6 (fun i => x i j)
      (graph_space_cotype_first (v j) (δ j) (hδ j) (fun i => x i j))
  simpa only [show (6:ℝ)^2 = 36 by norm_num] using lp_two_cotype_sum 6 x h
end
end FarmerJohnson.IntegralBlock
#print axioms FarmerJohnson.IntegralBlock.global_graph_cotype
