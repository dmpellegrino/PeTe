import LPChunks.GridLewisRelative
import LPChunks.AnalyticStageWitness
import LPChunks.LewisGridReduction

open scoped BigOperators RealInnerProductSpace
namespace PTLewis
open Finset Classical
noncomputable section
local instance (priority := low) (P : Prop) : Decidable P := Classical.propDecidable P
universe u v z
set_option maxHeartbeats 1500000

/-- Reduction of the support (Proposition 2.1), without the intermediate grid premise. -/
theorem proposition_2_1
    (p sigma : ℝ) (hp : 2 < p) (hs : 0 < sigma) :
    ∃ K : ℝ, 0 ≤ K ∧
      ∀ (I : Type v) [Fintype I] (V : Type z) [AddCommGroup V] [Module ℝ V]
        [FiniteDimensional ℝ V] (C : Type u) [Fintype C]
        (a : I → V →ₗ[ℝ] ℝ) (cost : C → I → ℝ),
        0 < rowRank a → 0 < Fintype.card I →
        128*(Fintype.card C : ℝ) ≤ (Fintype.card I : ℝ) →
        1 ≤ (Fintype.card I : ℝ)/(8*(rowRank a : ℝ)^(p/2)) →
        ∃ q : I → ℝ, (∀ i, 0 ≤ q i) ∧
          32*(univ.filter (fun i => q i ≠ 0)).card ≤ 27*Fintype.card I ∧
          (∀ j, (∑ i, q i*cost j i) = ∑ i, cost j i) ∧
          ∀ x : V, |∑ i, (q i-1)*|a i x|^p| ≤
            K*((Fintype.card I : ℝ)/(8*(rowRank a : ℝ)^(p/2)))^(-(1/(2+sigma)))*
              (∑ i, |a i x|^p) := by
  exact proposition_2_1_param (PTPairedGrid.grid_lewis_relative_param
    PTHeight.analytic_stage_contract_proved) p sigma hp hs

#print axioms proposition_2_1
end
end PTLewis

