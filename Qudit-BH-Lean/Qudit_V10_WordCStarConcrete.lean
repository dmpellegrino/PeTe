/- The concrete parity projections of the lifted word polynomials. -/
import Qudit_V10_WordCStarConcreteLift
import Qudit_V10_WordCStarParity
import Qudit_V10_WeightedIntegrationCompare
open scoped BigOperators InnerProductSpace
namespace QuditWordCStar
open Classical QuditLemma61 QuditLemma61.Stage2 QuditLemma52
open QuditBlockTrace QuditVacuum62 QuditWeightedConcrete QuditWeightedIntegration
noncomputable section
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 100000
variable {ν : Type*} [Fintype ν] {m r : ℕ}
local notation "W" => BW ν m r
local notation "A'" => algebra ν (Fin m)

theorem liftF_proj (b : ν → Fin r) (f : W → ℝ) (i : ν) :
    algProj (A:=A') (theta (A:=Fin m) ({i} : Finset ν)) (liftF b f) = liftF b (coeffProj b f i) := by
  apply Subtype.ext
  change (1/2:ℝ) • (F b f - parity {i} (F b f)) = F b (coeffProj b f i)
  rw [F_coeffProj,F_polynomial,P_projection]
  rw [parity,← IsScalarTower.algebraMap_smul ℂ (1/2:ℝ)]
  rw [map_div₀,map_one,map_ofNat]
  exact (projection_parity (Finset.univ.filter (Valid b)) (fun w => (f w : ℂ)) (siteLetterFin b) i).symm

#print axioms liftF_proj
end
end QuditWordCStar
