import Qudit_V10_WordCStarBaseNew
import Qudit_V10_WordCStarParity
open scoped BigOperators InnerProductSpace InnerProduct
open Set
namespace QuditWordCStar
open Classical QuditWordTrace QuditLemma61 QuditLemma61.Stage2 QuditLemma51Stage2 QuditVacuumClosure
noncomputable section
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 100000
variable {ν A : Type*}
local notation "F" => lp (fun _ : ν → Word A => ℂ) 2
local notation "B" => (F →L[ℂ] F)
theorem theta_trace (J : Finset ν) (X : algebra ν A) :
    (trace (ν := ν) (A := A)).toLinearMap (theta (A := A) J X) =
      (trace (ν := ν) (A := A)).toLinearMap X := by
  change (vacuumState ((theta (A := A) J X : algebra ν A) : B)).re = (vacuumState (X : B)).re
  rw [theta_coe]
  exact congrArg Complex.re (parity_vacuum J (X : B))

#print axioms theta_trace
end
end QuditWordCStar
