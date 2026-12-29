/- Genuine real seminorm for each fixed weight array in the manuscript. -/
import Qudit_V10_ResidualIntegrationFibres
import Qudit_V10_BlockConcrete
open scoped BigOperators InnerProductSpace
open Finset
namespace QuditResidualIntegration
open Classical QuditMatrixLeft QuditMainIntegration QuditExponentSelection QuditLemma31.HS
noncomputable section
attribute [local instance 10000] QuditMainIntegration.decEqUniform
variable {ν κ A : Type*} [Fintype ν] [Fintype κ] [Nonempty κ] [Fintype A] {d : ℕ}

theorem hs_add {I : Type*} [Fintype I] (T S : Op I) :
    matrixHS (T+S) = matrixHS T + matrixHS S := by
  ext ⟨i,j⟩
  simp [matrixHS_apply,ContinuousLinearMap.add_apply,lp.coeFn_add,mul_add]

theorem coeff_add' (X : ν→Option A→Op κ) (T S : Op (ν→κ)) (w : ν→Option A) :
    coeff X (T+S) w = coeff X T w + coeff X S w := by
  simp only [coeff,hsInner,hs_add,inner_add_right]

theorem coeff_smul' (X : ν→Option A→Op κ) (a : ℂ) (T : Op (ν→κ)) (w : ν→Option A) :
    coeff X (a • T) w = a * coeff X T w := by
  simp only [coeff,hsInner,QuditMainIntegration.matrixHS_smul,inner_smul_right]

def coeffFibre (X : ν→Option A→Op κ) (d : ℕ) (R : Finset ν)
    (T : Op (ν→κ)) : Op (ν→κ) :=
  initialFibre X (fun S t => coeff X T (groupWord (d:=d) S t)) R

theorem coeffFibre_add (X : ν→Option A→Op κ) (d : ℕ) (R : Finset ν)
    (T S : Op (ν→κ)) :
    coeffFibre X d R (T+S) = coeffFibre X d R T + coeffFibre X d R S := by
  unfold coeffFibre initialFibre groupPart
  simp_rw [coeff_add',add_smul,Finset.sum_add_distrib]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro U _
  by_cases h : R ⊆ U.val <;> simp [h]

theorem coeffFibre_smul (X : ν→Option A→Op κ) (d : ℕ) (R : Finset ν)
    (a : ℂ) (T : Op (ν→κ)) :
    coeffFibre X d R (a • T) = a • coeffFibre X d R T := by
  unfold coeffFibre initialFibre groupPart
  simp_rw [coeff_smul',← smul_smul]
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro U _
  by_cases h : R ⊆ U.val <;> simp [h,Finset.smul_sum]

def fixedWeightSeminorm (X : ν→Option A→Op κ) (d : ℕ) (j : Fin d)
    (w : Supports ν (d-j)→ℝ) (hw : ∀ R,0 ≤ w R) : Seminorm ℝ (Op (ν→κ)) :=
  Seminorm.of (fun T => ∑ R, w R * ‖matrixHS (coeffFibre X d R.val T)‖)
    (by
      intro T S
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_le_sum
      intro R _
      rw [coeffFibre_add,hs_add,← mul_add]
      exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (hw R))
    (by
      intro a T
      change (∑ R, w R * ‖matrixHS (coeffFibre X d R.val ((a:ℂ) • T))‖) = _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro R _
      rw [coeffFibre_smul,QuditMainIntegration.matrixHS_smul,norm_smul,Complex.norm_real]
      ring)

theorem fixedWeightSeminorm_group (X : ν→Option A→Op κ) (hX : BasisValid X)
    (b : Supports ν d → (Fin d→A)→ℂ) (j : Fin d)
    (w : Supports ν (d-j)→ℝ) (hw : ∀ R,0 ≤ w R) :
    fixedWeightSeminorm X d j w hw (groupOperator X b) =
      ∑ R, w R * QuditExponentDeduction.residual
        (fun S => ‖matrixHS (groupPart X b S)‖) j R := by
  change (∑ R, w R * ‖matrixHS (coeffFibre X d R.val (groupOperator X b))‖) = _
  apply Finset.sum_congr rfl
  intro R _
  unfold coeffFibre
  simp_rw [groupOperator_coeff X hX b]
  rw [initialFibre_residual X hX b j R]

end
end QuditResidualIntegration
#print axioms QuditResidualIntegration.fixedWeightSeminorm_group
