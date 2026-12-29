import Qudit_V10_WordCStarThetaTrace
import Qudit_V10_WordCStarConcreteLift
namespace QuditWordCStar
open QuditVacuum62 QuditLemma51Stage2
noncomputable section
set_option maxHeartbeats 2000000
variable {ν : Type*} {m : ℕ}
theorem trace_eq_τ (X : algebra ν (Fin m)) :
    (trace (ν := ν) (A := Fin m)).toLinearMap X =
      τ (wordInclusion (ν:=ν) (m:=m) X) := rfl
#print axioms trace_eq_τ
end
end QuditWordCStar
