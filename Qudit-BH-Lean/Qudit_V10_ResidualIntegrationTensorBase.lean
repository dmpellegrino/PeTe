/- One-block evaluation with original ambient tensor sites retained;
   evaluated sites are replaced by identity operators. -/
import Qudit_V10_ResidualIntegrationBlock
import Qudit_V10_BlockConcrete

open scoped BigOperators InnerProductSpace
open Finset
namespace QuditResidualIntegration
noncomputable section
open Classical QuditAmplification QuditLemma61 QuditMatrixLeft QuditLemma31.HS
open QuditTensorTwo QuditGlobalMatrixNorm QuditBlockConcrete
local instance (priority := 10000) decEqUniform (A : Type*) : DecidableEq A := Classical.decEq A
abbrev ROp (I : Type*) := (Sum2 I ℂ →L[ℂ] Sum2 I ℂ)
theorem matrixHS_canonical {I : Type*} [Fintype I] (d : DecidableEq I)
    (T : ROp I) : @matrixHS I _ d T = @matrixHS I _ (Classical.decEq I) T := by
  congr 1
  exact Subsingleton.elim _ _

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 200000

theorem conj_coord {I J : Type*} (p : I ≃ J) (T : ROp (I)) (x y : J) :
    unitaryConj (liftEquiv p) T (e y) x = T (e (p.symm y)) (p.symm x) := by
  have he : (liftEquiv p).symm (e y) = e (p.symm y) := by
    apply (liftEquiv p).injective
    simp [liftEquiv_e]
  rw [unitaryConj_apply,he,liftEquiv_coord]

theorem conj_hs {I J : Type*} [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]
    (p : I ≃ J) (T : ROp (I)) :
    ‖matrixHS (unitaryConj (liftEquiv p) T)‖ = ‖matrixHS T‖ := by
  have h : ‖matrixHS (unitaryConj (liftEquiv p) T)‖^2 = ‖matrixHS T‖^2 := by
    rw [matrixHS_norm_sq,matrixHS_norm_sq,← Fintype.card_congr p]
    simp_rw [QuditLocalHS.col_eq_e,conj_coord]
    congr 1
    apply Fintype.sum_equiv p.symm
    intro y
    exact Fintype.sum_equiv p.symm _ _ (fun x => rfl)
  nlinarith [norm_nonneg (matrixHS (unitaryConj (liftEquiv p) T)),
    norm_nonneg (matrixHS T)]

theorem tensor_one_amp {I J : Type*} (T : ROp (J)) :
    tensor₂ (1 : ROp (I)) T = flatAmp (ι:=I) T := by
  apply clm_ext_e
  intro y
  ext x
  rcases x with ⟨x,z⟩
  rcases y with ⟨y,w⟩
  rw [tensor₂_coord,flatAmp_basis]
  by_cases h : x=y <;> simp [e,lp.single_apply,h]

theorem amp_hs {I J : Type*} [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]
    (T : ROp (J)) : ‖matrixHS (flatAmp (ι:=I) T)‖ = ‖matrixHS T‖ := by
  rw [← tensor_one_amp]
  have h := hsInner_tensor₂ (1 : ROp (I)) 1 T T
  rw [hsInner_one,one_mul,hsInner_self,hsInner_self] at h
  have hp := Complex.ofReal_injective h
  simpa only [abs_of_nonneg (norm_nonneg _)] using (sq_eq_sq_iff_abs_eq_abs _ _).mp hp

section Tensor
variable {V κ J : Type*} [Fintype V] [Fintype κ] [Nonempty κ] [Fintype J]

def tensorOp (T : V → ROp (κ)) : ROp (V → κ) :=
  Classical.choose (QuditTensorPi.tensorPi_exists κ V T)

theorem tensorOp_coord (T : V → ROp (κ)) (x y : V → κ) :
    tensorOp T (e y) x = ∏ v, T v (e (y v)) (x v) := by
  simpa only [inner_e,tensorOp] using
    (Classical.choose_spec (QuditTensorPi.tensorPi_exists κ V T) x y)

def polynomial (X : J→V→ROp (κ)) (a : J → ℂ) : ROp (V→κ) :=
  ∑ i, a i • tensorOp (X i)

def replaceBlock (E : Finset V) (X : J→V→ROp (κ)) : J→V→ROp (κ) :=
  fun i w => if w ∈ E then 1 else X i w

theorem tensorOp_split (E : Finset V) (T : V→ROp (κ)) :
    unitaryConj (liftEquiv (QuditBlockConcrete.split (I:=κ) E)) (tensorOp T) =
      tensor₂ (tensorOp (fun w : ↥E => T w)) (tensorOp (fun w : {v : V // v ∉ E} => T w)) := by
  obtain ⟨X,Y,hX,hY,h⟩ := QuditBlockConcrete.split_factorized E T (tensorOp T) (tensorOp_coord T)
  rw [h]
  have hx : X = tensorOp (fun w : ↥E => T w) := by
    apply clm_ext_e
    intro y
    ext x
    rw [hX,tensorOp_coord]
  have hy : Y = tensorOp (fun w : {v : V // v ∉ E} => T w) := by
    apply clm_ext_e
    intro y
    ext x
    rw [hY,tensorOp_coord]
  rw [hx,hy]

theorem tensorOp_site {B : Type*} [Fintype B] (T : B→ROp (κ)) (w : B)
    (h : ∀ v, v ≠ w → T v = 1) :
    tensorOp T = site w (T w) := by
  apply clm_ext_e
  intro y
  ext x
  rw [tensorOp_coord,site_coord]
  apply Finset.prod_congr rfl
  intro v hv
  by_cases he : v=w <;> simp [he,h]

theorem tensorOp_identity {B : Type*} [Fintype B] (T : B→ROp (κ))
    (h : ∀ v, T v = 1) : tensorOp T = 1 :=
  factorized_one T (tensorOp T) (tensorOp_coord T) h

theorem polynomial_split (E : Finset V) (X : J→V→ROp (κ)) (a : J→ℂ) (v : J→↥E)
    (h : ∀ i (w : ↥E), w ≠ v i → X i w = 1) :
    unitaryConj (liftEquiv (QuditBlockConcrete.split (I:=κ) E)) (polynomial X a) =
      ∑ i, a i • tensor₂ (site (v i) (X i (v i)))
        (tensorOp (fun w : {w : V // w ∉ E} => X i w)) := by
  unfold polynomial
  rw [unitaryConj_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [unitaryConj_smul,tensorOp_split,tensorOp_site _ (v i) (h i)]

theorem replaced_split (E : Finset V) (X : J→V→ROp (κ)) (a : J→ℂ) :
    unitaryConj (liftEquiv (QuditBlockConcrete.split (I:=κ) E))
      (polynomial (replaceBlock E X) a) =
      flatAmp (ι:=↥E→κ) (∑ i, a i • tensorOp (fun w : {w : V // w ∉ E} => X i w)) := by
  unfold polynomial
  rw [unitaryConj_sum,flatAmp_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [unitaryConj_smul,tensorOp_split,tensorOp_identity _ (fun w => by simp [replaceBlock,w.property]),
    tensor_one_amp,flatAmp_smul]
  congr 2
  congr 1
  funext w
  simp [replaceBlock,w.property]

def evalCoeff (E : Finset V) (X : J→V→ROp (κ)) (a : J→ℂ) (v : J→↥E)
    (eps del : (↥E×κ) → Bool) : J→ℂ :=
  fun i => a i * localEval (v i) (X i (v i)) eps del


end Tensor
#print axioms conj_hs
#print axioms amp_hs
#print axioms tensorOp_split
#print axioms replaced_split
end
end QuditResidualIntegration
