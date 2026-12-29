/- One-block evaluation with original ambient tensor sites retained;
   evaluated sites are replaced by identity operators. -/
import Qudit_V10_ResidualIntegrationTensorBase
import Mathlib.Algebra.Order.BigOperators.Expect

open scoped BigOperators InnerProductSpace
open Finset
namespace QuditResidualIntegration
noncomputable section
open Classical QuditAmplification QuditLemma61 QuditMatrixLeft QuditLemma31.HS
open QuditTensorTwo QuditGlobalMatrixNorm QuditBlockConcrete
attribute [local instance 10000] decEqUniform
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 100000
section Tensor
variable {V κ J : Type*} [Fintype V] [Fintype κ] [Nonempty κ] [Fintype J]

/-- Exact one-block estimates with an unchanged ambient space; the
    signs appear only in the new coefficients and the active block
    is replaced by identity. -/
theorem one_block_ambient (E : Finset V) (X : J→V→ROp (κ)) (a : J→ℂ)
    (v : J→↥E)
    (h : ∀ i (w : ↥E), w ≠ v i → X i w = 1)
    (htrace : ∀ i, QuditLocalHS.normalizedTrace (X i (v i)) = 0) :
    (∀ eps del : (↥E×κ) → Bool,
      ‖polynomial (replaceBlock E X) (evalCoeff E X a v eps del)‖ ≤
        4*Real.sqrt (Fintype.card κ : ℝ)*‖polynomial X a‖) ∧
    ‖matrixHS (polynomial X a)‖ / 3 ≤
      (𝔼 eps : (↥E×κ) → Bool, 𝔼 del : (↥E×κ) → Bool,
        ‖matrixHS (polynomial (replaceBlock E X) (evalCoeff E X a v eps del))‖) := by
  let U := liftEquiv (QuditBlockConcrete.split (I:=κ) E)
  have hp := polynomial_split E X a v h
  have hh := one_block v (fun i => X i (v i))
    (fun i => tensorOp (fun w : {w : V // w ∉ E} => X i w)) a htrace
  rw [← hp] at hh
  constructor
  · intro eps del
    have hq := replaced_split E X (evalCoeff E X a v eps del)
    rw [← unitaryConj_norm U, hq,flatAmp_norm_eq]
    simpa only [unitaryConj_norm,evalCoeff] using hh.1 eps del
  · rw [← conj_hs (QuditBlockConcrete.split (I:=κ) E) (polynomial X a)]
    have hlow := hh.2
    try simp only [matrixHS_canonical] at hlow
    try simp only [matrixHS_canonical]
    apply hlow.trans
    have heq (eps del : (↥E×κ) → Bool) :
        ‖matrixHS (∑ i, (a i * localEval (v i) (X i (v i)) eps del) •
          tensorOp (fun w : {w : V // w ∉ E} => X i w))‖ =
        ‖matrixHS (polynomial (replaceBlock E X) (evalCoeff E X a v eps del))‖ := by
      rw [← conj_hs (QuditBlockConcrete.split (I:=κ) E)
        (polynomial (replaceBlock E X) (evalCoeff E X a v eps del)),
        replaced_split,amp_hs]
      rfl
    try simp only [matrixHS_canonical] at heq
    simp_rw [heq]
    apply le_of_eq
    congr 1
    all_goals first
      | exact Subsingleton.elim _ _
      | (apply Finset.ext; simp)
      | (funext i; congr 1; all_goals first | exact Subsingleton.elim _ _ | apply Finset.ext; simp)

end Tensor
#print axioms conj_hs
#print axioms amp_hs
#print axioms one_block_ambient
end
end QuditResidualIntegration
