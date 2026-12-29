/- Exact Hilbert-Schmidt identification for the initial residual fibre F_0. -/
import Qudit_V10_MainIntegrationBasis
import Qudit_V10_ResidualIntegrationTensorBase

open scoped BigOperators InnerProductSpace
open Finset
namespace QuditResidualIntegration
open Classical QuditMatrixLeft QuditLemma31.HS QuditExponentSelection QuditMainIntegration QuditExponentDeduction
noncomputable section
attribute [local instance 10000] QuditMainIntegration.decEqUniform
variable {ν κ A : Type*} [Fintype ν] [Fintype κ] [Nonempty κ] [Fintype A] {d : ℕ}
set_option maxHeartbeats 300000

def initialFibre (X : ν→Option A→Op κ)
    (b : Supports ν d → (Fin d→A) → ℂ) (R : Finset ν) : Op (ν→κ) :=
  ∑ S : Supports ν d, if R ⊆ S.val then groupPart X b S else 0

theorem initialFibre_eq (X : ν→Option A→Op κ)
    (b : Supports ν d → (Fin d→A) → ℂ) (R : Finset ν) :
    initialFibre X b R = groupOperator X (fun S t => if R ⊆ S.val then b S t else 0) := by
  unfold initialFibre groupOperator
  apply Finset.sum_congr rfl
  intro S _
  by_cases h : R ⊆ S.val <;> simp [h,groupPart]

theorem groupOperator_parseval_sq (X : ν→Option A→Op κ) (hX : BasisValid X)
    (b : Supports ν d → (Fin d→A) → ℂ) :
    ‖matrixHS (groupOperator X b)‖^2 = ∑ S : Supports ν d, ∑ t, ‖b S t‖^2 := by
  let f : Supports ν d × (Fin d→A) → ν→Option A := fun p => groupWord p.1 p.2
  have ho := (word_orthonormal X hX).comp f groupWord_pair_injective
  have hh := ho.inner_sum (fun p => b p.1 p.2) (fun p => b p.1 p.2) Finset.univ
  simp only [Fintype.sum_prod_type] at hh
  change ⟪∑ S, ∑ t, b S t • matrixHS (tensorWord X (groupWord S t)),
          ∑ S, ∑ t, b S t • matrixHS (tensorWord X (groupWord S t))⟫_ℂ =
        ∑ S, ∑ t, (starRingEnd ℂ) (b S t) * b S t at hh
  have he : matrixHS (groupOperator X b) = ∑ S, ∑ t,
        b S t • matrixHS (tensorWord X (groupWord S t)) := by
    rw [groupOperator,matrixHS_sum]
    simp_rw [groupPart,matrixHS_sum,QuditMainIntegration.matrixHS_smul]
  rw [← he,inner_self_eq_norm_sq_to_K] at hh
  simp_rw [Complex.conj_mul',← Complex.ofReal_pow] at hh
  apply Complex.ofReal_injective
  simpa only [Complex.ofReal_sum, Complex.ofReal_pow] using hh

/-- The exact identity c_R = ‖F_0‖₂, without assuming support orthogonality. -/
theorem initialFibre_residual (X : ν→Option A→Op κ) (hX : BasisValid X)
    (b : Supports ν d → (Fin d→A) → ℂ) (j : Fin d) (R : Supports ν (d-j)) :
    ‖matrixHS (initialFibre X b R.val)‖ =
      residual (fun S => ‖matrixHS (groupPart X b S)‖) j R := by
  rw [initialFibre_eq,QuditExponentDeduction.residual]
  have hh := groupOperator_parseval_sq X hX
    (fun S t => if R.val ⊆ S.val then b S t else 0)
  simp_rw [matrixHS_canonical] at hh ⊢
  rw [← Real.sqrt_sq (norm_nonneg
    (matrixHS (groupOperator X (fun S t => if R.val ⊆ S.val then b S t else 0)))),hh]
  congr 1
  unfold cSquare
  apply Finset.sum_bij (fun S _ => S)
  · simp
  · intro a _ b _ he
    exact he
  · intro b _
    exact ⟨b,Finset.mem_univ _,rfl⟩
  · intro S _
    by_cases h : R.val ⊆ S.val
    · simp only [if_pos h]
      have hs := groupPart_parseval_sq X hX b S
      simpa only [matrixHS_canonical] using hs.symm
    · simp [h]

end
end QuditResidualIntegration
#print axioms QuditResidualIntegration.initialFibre_residual
