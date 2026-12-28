import FarmerJohnson.LipZeroSpace
import FarmerJohnson.LpTwoBidual

/-! Linear functionals are genuine pointed Lipschitz functions with no
increase in norm. Restriction to these linear functionals induces a
contraction from the Lip₀ dual onto the linear bidual on evaluation vectors. -/
open scoped ENNReal NNReal
namespace FarmerJohnson.LipZero
open NormedSpace
set_option synthInstance.maxHeartbeats 120000
set_option maxHeartbeats 1000000
noncomputable section
variable (Y : Type*) [NormedAddCommGroup Y] [NormedSpace ℝ Y]

def includeDualFun (f : Dual ℝ Y) : Lip0Space Y :=
  ofLipschitz Y f ‖f‖₊ f.lipschitz f.map_zero

theorem includeDual_value (f : Dual ℝ Y) (x : Y) :
    value Y (includeDualFun Y f) x = f x :=
  ofLipschitz_eval Y f ‖f‖₊ f.lipschitz f.map_zero x

theorem includeDualFun_norm_le (f : Dual ℝ Y) : ‖includeDualFun Y f‖ ≤ ‖f‖ :=
  ofLipschitz_norm_le Y f ‖f‖₊ f.lipschitz f.map_zero

def includeDualLinear : Dual ℝ Y →ₗ[ℝ] Lip0Space Y where
  toFun := includeDualFun Y
  map_add' f g := by
    apply Subtype.ext
    apply Subtype.ext
    funext p
    change quotient Y (f+g) p = quotient Y f p+quotient Y g p
    simp only [quotient,ContinuousLinearMap.add_apply,ContinuousLinearMap.coe_add,Pi.add_apply,← add_div]
    ring
  map_smul' c f := by
    apply Subtype.ext
    apply Subtype.ext
    funext p
    change quotient Y (c • f) p = c*quotient Y f p
    simp [quotient,mul_sub,mul_div_assoc]
    ring

def includeDual : Dual ℝ Y →L[ℝ] Lip0Space Y :=
  (includeDualLinear Y).mkContinuous 1 (fun f => by
    change ‖includeDualFun Y f‖ ≤ 1*‖f‖
    rw [one_mul]
    exact includeDualFun_norm_le Y f)

theorem includeDual_norm_le (f : Dual ℝ Y) : ‖includeDual Y f‖ ≤ ‖f‖ :=
  includeDualFun_norm_le Y f

def restrictFun (φ : Dual ℝ (Lip0Space Y)) : Dual ℝ (Dual ℝ Y) :=
  φ.comp (includeDual Y)

theorem restrictFun_norm_le (φ : Dual ℝ (Lip0Space Y)) :
    ‖restrictFun Y φ‖ ≤ ‖φ‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro f
  change ‖φ (includeDual Y f)‖ ≤ ‖φ‖*‖f‖
  exact (φ.le_opNorm _).trans (mul_le_mul_of_nonneg_left (includeDual_norm_le Y f) (norm_nonneg _))

def restrictLinear : Dual ℝ (Lip0Space Y) →ₗ[ℝ] Dual ℝ (Dual ℝ Y) where
  toFun := restrictFun Y
  map_add' φ ψ := by ext f; rfl
  map_smul' c φ := by ext f; rfl

def restrict : Dual ℝ (Lip0Space Y) →L[ℝ] Dual ℝ (Dual ℝ Y) :=
  (restrictLinear Y).mkContinuous 1 (fun φ => by
    change ‖restrictFun Y φ‖ ≤ 1*‖φ‖
    rw [one_mul]
    exact restrictFun_norm_le Y φ)

theorem restrict_lipschitz : LipschitzWith 1 (restrict Y) := by
  apply LipschitzWith.of_dist_le_mul
  intro φ ψ
  rw [NNReal.coe_one,one_mul,dist_eq_norm,dist_eq_norm,← map_sub]
  exact restrictFun_norm_le Y _

theorem restrict_evaluation (x : Y) :
    restrict Y (evaluation Y x) = inclusionInDoubleDual ℝ Y x := by
  ext f
  change value Y (includeDualFun Y f) x = f x
  exact includeDual_value Y f x

variable {J : Type*} (E : J → Type*) [∀ j, NormedAddCommGroup (E j)]
  [∀ j, NormedSpace ℝ (E j)] [∀ j, FiniteDimensional ℝ (E j)]

/-- The genuine Lip₀ dual of the ℓ₂ sum has an actual contractive
retraction to the sum, fixing canonical evaluation vectors. -/
def sumEvaluationRetraction : Dual ℝ (Lip0Space (Bidual.L2Sum E)) →L[ℝ] Bidual.L2Sum E :=
  (Bidual.retract E).comp (restrict (Bidual.L2Sum E))

theorem sumEvaluationRetraction_lipschitz :
    LipschitzWith 1 (sumEvaluationRetraction E) := by
  simpa using (Bidual.retract_lipschitz E).comp (restrict_lipschitz (Bidual.L2Sum E))

theorem sumEvaluationRetraction_left_inverse (x : Bidual.L2Sum E) :
    sumEvaluationRetraction E (evaluation (Bidual.L2Sum E) x) = x := by
  change Bidual.retract E (restrict (Bidual.L2Sum E) (evaluation (Bidual.L2Sum E) x)) = x
  rw [restrict_evaluation,Bidual.retract_left_inverse]

end
end FarmerJohnson.LipZero
#print axioms FarmerJohnson.LipZero.includeDual_value
#print axioms FarmerJohnson.LipZero.includeDualFun_norm_le
#print axioms FarmerJohnson.LipZero.includeDual_norm_le
#print axioms FarmerJohnson.LipZero.restrictFun_norm_le
#print axioms FarmerJohnson.LipZero.restrict_lipschitz
#print axioms FarmerJohnson.LipZero.restrict_evaluation
#print axioms FarmerJohnson.LipZero.sumEvaluationRetraction_lipschitz
#print axioms FarmerJohnson.LipZero.sumEvaluationRetraction_left_inverse
