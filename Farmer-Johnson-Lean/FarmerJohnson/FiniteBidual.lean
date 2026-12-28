import Mathlib.Analysis.Normed.Module.Dual
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! For finite-dimensional real normed spaces, the canonical continuous
double-dual inclusion is onto, by comparison with the algebraic dual.
The inverse is an actual linear isometry. -/
namespace FarmerJohnson.Bidual
open NormedSpace
noncomputable section

variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

instance finiteDimensional_continuousDual : FiniteDimensional ℝ (Dual ℝ E) :=
  (LinearMap.toContinuousLinearMap : Module.Dual ℝ E ≃ₗ[ℝ] Dual ℝ E).finiteDimensional

theorem finrank_continuousDual :
    Module.finrank ℝ (Dual ℝ E) = Module.finrank ℝ E := by
  rw [← (LinearMap.toContinuousLinearMap : Module.Dual ℝ E ≃ₗ[ℝ] Dual ℝ E).finrank_eq]
  exact Subspace.dual_finrank_eq

theorem finite_bidual_surjective :
    Function.Surjective (inclusionInDoubleDual ℝ E) := by
  have hdim : Module.finrank ℝ E = Module.finrank ℝ (Dual ℝ (Dual ℝ E)) := by
    rw [finrank_continuousDual,finrank_continuousDual]
  apply (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp
  exact (inclusionInDoubleDualLi ℝ (E:=E)).injective

def bidualEquiv : E ≃ₗᵢ[ℝ] Dual ℝ (Dual ℝ E) :=
  LinearIsometryEquiv.ofSurjective (inclusionInDoubleDualLi ℝ (E:=E)) (finite_bidual_surjective E)

theorem bidualEquiv_apply (x : E) (f : Dual ℝ E) : bidualEquiv E x f = f x := rfl

theorem bidualInverse_apply (φ : Dual ℝ (Dual ℝ E)) (f : Dual ℝ E) :
    f ((bidualEquiv E).symm φ) = φ f := by
  have h := congrArg (fun g : Dual ℝ (Dual ℝ E) => g f) ((bidualEquiv E).apply_symm_apply φ)
  simpa only [bidualEquiv_apply] using h

end
end FarmerJohnson.Bidual
#print axioms FarmerJohnson.Bidual.finrank_continuousDual
#print axioms FarmerJohnson.Bidual.finite_bidual_surjective
#print axioms FarmerJohnson.Bidual.bidualEquiv_apply
#print axioms FarmerJohnson.Bidual.bidualInverse_apply
