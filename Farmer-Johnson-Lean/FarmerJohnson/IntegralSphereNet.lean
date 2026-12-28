import FarmerJohnson.IntegralFiniteNet
import Mathlib.Analysis.Normed.Module.FiniteDimension
open scoped BigOperators
namespace FarmerJohnson.IntegralBlock
noncomputable section
variable {d : ℕ}

abbrev L1Vec (d : ℕ) := PiLp 1 (fun _ : Fin d => ℝ)
abbrev L2Vec (d : ℕ) := PiLp 2 (fun _ : Fin d => ℝ)

def oneToTwo (d : ℕ) : L1Vec d ≃ₗ[ℝ] L2Vec d :=
  (WithLp.linearEquiv 1 ℝ (Fin d → ℝ)).trans (WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).symm

theorem l2_distance_le_l1 (x y : L1Vec d) :
    dist (oneToTwo d x) (oneToTwo d y) ≤ dist x y := by
  rw [PiLp.dist_eq_of_L2, PiLp.dist_eq_of_L1]
  change Real.sqrt (∑ i, dist (x i) (y i)^2) ≤ ∑ i, dist (x i) (y i)
  apply Real.sqrt_le_iff.mpr
  exact ⟨Finset.sum_nonneg (fun i _ => dist_nonneg),
    Finset.sum_sq_le_sq_sum_of_nonneg (fun i _ => dist_nonneg)⟩

theorem euclidean_sphere_net (d : ℕ) (δ : ℝ) (hδ : 0 < δ) :
    ∃ s : Finset (L1Vec d),
      (∀ x ∈ s, ‖oneToTwo d x‖ = 1) ∧
      (∀ x ∈ s, ∀ y ∈ s, x ≠ y → δ ≤ dist x y) ∧
      ∀ x : L1Vec d, ‖oneToTwo d x‖=1 → ∃ y ∈ s, dist x y < δ := by
  let A : Set (L1Vec d) := (oneToTwo d).symm '' Metric.sphere (0 : L2Vec d) 1
  have hA : IsCompact A :=
    (isCompact_sphere (0 : L2Vec d) 1).image
      (oneToTwo d).symm.toLinearMap.continuous_of_finiteDimensional
  have hmem (x : L1Vec d) : x ∈ A ↔ ‖oneToTwo d x‖ = 1 := by
    constructor
    · rintro ⟨y,hy,rfl⟩
      simpa [Metric.mem_sphere,dist_zero_right] using hy
    · intro hx
      exact ⟨oneToTwo d x, by simpa [Metric.mem_sphere,dist_zero_right] using hx,
        (oneToTwo d).symm_apply_apply x⟩
  obtain ⟨s,hs,hsep,hcov⟩ := compact_separated_net A hA δ hδ
  exact ⟨s,fun x hx => (hmem x).1 (hs hx),hsep,fun x hx => hcov x ((hmem x).2 hx)⟩

end
end FarmerJohnson.IntegralBlock
#print axioms FarmerJohnson.IntegralBlock.l2_distance_le_l1
#print axioms FarmerJohnson.IntegralBlock.euclidean_sphere_net
