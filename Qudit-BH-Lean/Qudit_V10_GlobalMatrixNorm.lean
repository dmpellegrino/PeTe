/- Global amplification norm in Lemma 6.1. Reindexing the tensor product
   fibres collects all row indices into the original matrix coordinate
   and all column/Fock indices into an auxiliary direct sum. -/
import Qudit_V10_TensorTwo
import Qudit_V10_MatrixLeft
open scoped BigOperators InnerProductSpace
namespace QuditGlobalMatrixNorm
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 100000
open Classical QuditAmplification QuditLemma61 QuditTensorTwo
noncomputable section
local notation "H(" I ")" => Sum2 I ℂ

section Conjugation
variable {I J : Type*}

/-- Change of orthonormal coordinates, represented by a genuine
linear isometry equivalence. -/
def unitaryConj (U : H(I) ≃ₗᵢ[ℂ] H(J)) (T : H(I) →L[ℂ] H(I)) :
    H(J) →L[ℂ] H(J) :=
  U.toContinuousLinearEquiv.toContinuousLinearMap.comp
    (T.comp U.symm.toContinuousLinearEquiv.toContinuousLinearMap)

@[simp] theorem unitaryConj_apply (U : H(I) ≃ₗᵢ[ℂ] H(J))
    (T : H(I) →L[ℂ] H(I)) (x : H(J)) :
    unitaryConj U T x = U (T (U.symm x)) := rfl

theorem unitaryConj_norm (U : H(I) ≃ₗᵢ[ℂ] H(J)) (T : H(I) →L[ℂ] H(I)) :
    ‖unitaryConj U T‖ = ‖T‖ := by
  apply le_antisymm
  · apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
    intro x
    rw [unitaryConj_apply, U.norm_map, ← U.symm.norm_map x]
    exact T.le_opNorm _
  · apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
    intro x
    have h := (unitaryConj U T).le_opNorm (U x)
    simpa only [unitaryConj_apply,LinearIsometryEquiv.symm_apply_apply,U.norm_map] using h

theorem unitaryConj_add (U : H(I) ≃ₗᵢ[ℂ] H(J)) (T S : H(I) →L[ℂ] H(I)) :
    unitaryConj U (T+S) = unitaryConj U T + unitaryConj U S := by
  ext x j
  simp [unitaryConj_apply,map_add]

theorem unitaryConj_smul (U : H(I) ≃ₗᵢ[ℂ] H(J)) (z : ℂ) (T : H(I) →L[ℂ] H(I)) :
    unitaryConj U (z • T) = z • unitaryConj U T := by
  ext x j
  simp [unitaryConj_apply,map_smul,lp.coeFn_smul]

theorem unitaryConj_zero (U : H(I) ≃ₗᵢ[ℂ] H(J)) :
    unitaryConj U 0 = 0 := by
  ext x j
  simp

theorem unitaryConj_sum {S : Type*} (U : H(I) ≃ₗᵢ[ℂ] H(J))
    (s : Finset S) (T : S → H(I) →L[ℂ] H(I)) :
    unitaryConj U (∑ i ∈ s,T i) = ∑ i ∈ s,unitaryConj U (T i) := by
  induction s using Finset.induction_on with
  | empty => simp [unitaryConj_zero]
  | insert i s hi ih => rw [Finset.sum_insert hi,unitaryConj_add,ih,Finset.sum_insert hi]

theorem unitaryConj_polynomial_norm {S : Type*} (U : H(I) ≃ₗᵢ[ℂ] H(J))
    (s : Finset S) (c : S → ℂ) (T : S → H(I) →L[ℂ] H(I)) :
    ‖∑ i ∈ s, c i • unitaryConj U (T i)‖ = ‖∑ i ∈ s,c i • T i‖ := by
  simp_rw [← unitaryConj_smul]
  rw [← unitaryConj_sum,unitaryConj_norm]
end Conjugation

section DirectAmplification
variable {I G : Type*}

theorem flatAmp_add (T S : H(I) →L[ℂ] H(I)) :
    (flatAmp (ι:=G) (T+S)) = flatAmp T + flatAmp S := by
  ext x p
  rcases p with ⟨g,i⟩
  simp [flatAmp_apply,lp.coeFn_add]

theorem flatAmp_smul (z : ℂ) (T : H(I) →L[ℂ] H(I)) :
    (flatAmp (ι:=G) (z • T)) = z • (flatAmp (ι:=G) T) := by
  ext x p
  rcases p with ⟨g,i⟩
  simp [flatAmp_apply,lp.coeFn_smul]

theorem flatAmp_zero :
    (flatAmp (ι:=G) (0 : H(I) →L[ℂ] H(I))) = 0 := by
  ext x p
  rcases p with ⟨g,i⟩
  simp [flatAmp_apply]

theorem flatAmp_sum {S : Type*} (s : Finset S) (T : S → H(I) →L[ℂ] H(I)) :
    (flatAmp (ι:=G) (∑ i ∈ s,T i)) = ∑ i ∈ s,flatAmp (T i) := by
  induction s using Finset.induction_on with
  | empty => simp [flatAmp_zero]
  | insert i s hi ih => rw [Finset.sum_insert hi,flatAmp_add,ih,Finset.sum_insert hi]

theorem flatAmp_polynomial_norm [Nonempty G] {S : Type*} (s : Finset S)
    (c : S → ℂ) (T : S → H(I) →L[ℂ] H(I)) :
    ‖∑ i ∈ s,c i • (flatAmp (ι:=G) (T i))‖ = ‖∑ i ∈ s,c i • T i‖ := by
  simp_rw [← flatAmp_smul]
  rw [← flatAmp_sum,flatAmp_norm_eq]

/-- The elementary matrix entry in the directly summed Hilbert space
is zero unless the extra fibre index is equal. -/
theorem flatAmp_entry (T : H(I) →L[ℂ] H(I)) (g h : G) (x y : I) :
    ⟪e (g,x),flatAmp T (e (h,y))⟫_ℂ =
      if g=h then ⟪e x,T (e y)⟫_ℂ else 0 := by
  simp only [inner_e,flatAmp_basis]
end DirectAmplification

section Regrouping
variable {ν I G : Type*}

/-- The finite or infinite number of sites is not relevant for regrouping
indices: each global index is exactly a fibre configuration and a row
configuration. -/
def regroup : (ν → I × G) ≃ ((ν → G) × (ν → I)) where
  toFun x := (fun v => (x v).2, fun v => (x v).1)
  invFun x v := (x.2 v,x.1 v)
  left_inv x := by funext v; exact Prod.eta (x v)
  right_inv x := by cases x; rfl

/-- Representation of the global original row operator on the global
product of column/word and row indices. -/
def globalAmp (T : H(ν → I) →L[ℂ] H(ν → I)) :
    H(ν → I × G) →L[ℂ] H(ν → I × G) :=
  unitaryConj (liftEquiv (regroup (ν:=ν) (I:=I) (G:=G))).symm (flatAmp T)

/-- Exact norm equality for the whole original tensor space, not merely
an upper bound for individual elementary terms. -/
theorem globalAmp_norm [Nonempty G] (T : H(ν → I) →L[ℂ] H(ν → I)) :
    ‖globalAmp (G:=G) T‖ = ‖T‖ := by
  rw [globalAmp,unitaryConj_norm,flatAmp_norm_eq]

theorem globalAmp_polynomial_norm [Nonempty G] {S : Type*} (s : Finset S)
    (c : S → ℂ) (T : S → H(ν → I) →L[ℂ] H(ν → I)) :
    ‖∑ i ∈ s,c i • globalAmp (G:=G) (T i)‖ = ‖∑ i ∈ s,c i • T i‖ := by
  unfold globalAmp
  rw [unitaryConj_polynomial_norm,flatAmp_polynomial_norm]

/-- Local row operator amplified by an arbitrary auxiliary fibre. -/
def localAmp (T : H(I) →L[ℂ] H(I)) : H(I × G) →L[ℂ] H(I × G) :=
  unitaryConj (liftEquiv (Equiv.prodComm G I)) (flatAmp T)

theorem localAmp_norm [Nonempty G] (T : H(I) →L[ℂ] H(I)) :
    ‖localAmp (G:=G) T‖ = ‖T‖ := by rw [localAmp,unitaryConj_norm,flatAmp_norm_eq]

theorem localAmp_entry (T : H(I) →L[ℂ] H(I)) (x y : I × G) :
    ⟪e x,localAmp T (e y)⟫_ℂ =
      if x.2=y.2 then ⟪e x.1,T (e y.1)⟫_ℂ else 0 := by
  rw [localAmp,unitaryConj_apply]
  have h := (liftEquiv (Equiv.prodComm G I)).symm.inner_map_eq_flip (e x)
    (flatAmp T ((liftEquiv (Equiv.prodComm G I)).symm (e y)))
  simp only [LinearIsometryEquiv.symm_symm] at h
  rw [← h]
  -- Rewrite both inverse-basis vectors as their reindexed counterparts.
  have hx : (liftEquiv (Equiv.prodComm G I)).symm (e x) = e (x.2,x.1) := by
    apply (liftEquiv (Equiv.prodComm G I)).injective
    simp [liftEquiv_e]
  have hy : (liftEquiv (Equiv.prodComm G I)).symm (e y) = e (y.2,y.1) := by
    apply (liftEquiv (Equiv.prodComm G I)).injective
    simp [liftEquiv_e]
  rw [hx,hy,flatAmp_entry]

theorem globalAmp_entry (T : H(ν → I) →L[ℂ] H(ν → I)) (x y : ν → I × G) :
    ⟪e x,globalAmp T (e y)⟫_ℂ =
      if (fun v => (x v).2) = (fun v => (y v).2) then
        ⟪e (fun v => (x v).1), T (e (fun v => (y v).1))⟫_ℂ else 0 := by
  rw [globalAmp,unitaryConj_apply]
  simp only [LinearIsometryEquiv.symm_symm]
  have h := (liftEquiv (regroup (ν:=ν) (I:=I) (G:=G))).inner_map_eq_flip
    (e x) (flatAmp T (liftEquiv (regroup (ν:=ν) (I:=I) (G:=G)) (e y)))
  rw [← h]
  simp only [liftEquiv_e,regroup,Equiv.coe_fn_mk,flatAmp_entry]

/-- The factorized entries of an elementary tensor are preserved by global
amplification. This verifies the precise factorization premise in the
compression proof. -/
theorem globalAmp_factorized [Fintype ν]
    (T : H(ν → I) →L[ℂ] H(ν → I))
    (Ts : ν → H(I) →L[ℂ] H(I))
    (hT : ∀ x y, ⟪e x,T (e y)⟫_ℂ = ∏ v, ⟪e (x v),Ts v (e (y v))⟫_ℂ) :
    ∀ x y : ν → I × G, ⟪e x,globalAmp T (e y)⟫_ℂ =
      ∏ v, ⟪e (x v),localAmp (Ts v) (e (y v))⟫_ℂ := by
  intro x y
  rw [globalAmp_entry]
  simp_rw [localAmp_entry]
  by_cases h : (fun v => (x v).2) = (fun v => (y v).2)
  · rw [if_pos h,hT]
    apply Finset.prod_congr rfl
    intro v _
    rw [if_pos (congr_fun h v)]
  · rw [if_neg h]
    have hv : ∃ v, (x v).2 ≠ (y v).2 := by
      by_contra! hn
      exact h (funext hn)
    obtain ⟨v,hv⟩ := hv
    exact (Finset.prod_eq_zero (Finset.mem_univ v) (if_neg hv)).symm

/-- After any prescribed unitary change of the total tensor coordinates
(for instance the tensor product of the local Hilbert-Schmidt basis changes),
the actual polynomial has exactly the original matrix operator norm. -/
theorem globalAmp_changed_basis_polynomial_norm [Nonempty G] {S K : Type*}
    (U : H(ν → I × G) ≃ₗᵢ[ℂ] H(K))
    (s : Finset S) (c : S → ℂ) (T : S → H(ν → I) →L[ℂ] H(ν → I)) :
    ‖∑ i ∈ s,c i • unitaryConj U (globalAmp (G:=G) (T i))‖ =
      ‖∑ i ∈ s,c i • T i‖ := by
  rw [unitaryConj_polynomial_norm,globalAmp_polynomial_norm]
end Regrouping

section HSWord
variable {ν I C G : Type*}

/-- Left multiplication on the Hilbert--Schmidt space, expressed in the
chosen HS basis, and augmented by a word fibre. -/
def localHSWordAmp (W : H(I × I) ≃ₗᵢ[ℂ] H(C))
    (T : H(I) →L[ℂ] H(I)) : H(C × G) →L[ℂ] H(C × G) :=
  localAmp (G:=G) (unitaryConj W (localAmp (G:=I) T))

/-- The same construction on all sites; its norm is exactly the original
global operator norm, including for arbitrary polynomials. -/
def globalHSWordAmp (U : H(ν → I × I) ≃ₗᵢ[ℂ] H(ν → C))
    (T : H(ν → I) →L[ℂ] H(ν → I)) : H(ν → C × G) →L[ℂ] H(ν → C × G) :=
  globalAmp (G:=G) (unitaryConj U (globalAmp (G:=I) T))

theorem globalHSWordAmp_polynomial_norm [Nonempty I] [Nonempty G] {S : Type*}
    (U : H(ν → I × I) ≃ₗᵢ[ℂ] H(ν → C))
    (s : Finset S) (c : S → ℂ) (T : S → H(ν → I) →L[ℂ] H(ν → I)) :
    ‖∑ i ∈ s,c i • globalHSWordAmp (G:=G) U (T i)‖ = ‖∑ i ∈ s,c i • T i‖ := by
  unfold globalHSWordAmp
  rw [globalAmp_polynomial_norm,unitaryConj_polynomial_norm,globalAmp_polynomial_norm]

/-- Row-major version of normalized HS coordinates. -/
def rowMatrixHS [Fintype I] (T : H(I) →L[ℂ] H(I)) : H(I × I) :=
  liftEquiv (Equiv.prodComm I I) (QuditMatrixLeft.matrixHS T)

theorem localAmp_rowMatrixHS [Fintype I] (T S : H(I) →L[ℂ] H(I)) :
    localAmp (G:=I) T (rowMatrixHS S) = rowMatrixHS (T.comp S) := by
  simp only [localAmp,unitaryConj_apply,rowMatrixHS,LinearIsometryEquiv.symm_apply_apply]
  rw [← QuditMatrixLeft.leftMult, QuditMatrixLeft.leftMult_matrixHS]

theorem unitaryConj_inner (U : H(I) ≃ₗᵢ[ℂ] H(C))
    (T : H(I) →L[ℂ] H(I)) (x y : H(C)) :
    ⟪x,unitaryConj U T y⟫_ℂ = ⟪U.symm x,T (U.symm y)⟫_ℂ := by
  rw [unitaryConj_apply]
  simpa only [LinearIsometryEquiv.symm_symm] using
    (U.symm.inner_map_eq_flip x (T (U.symm y))).symm

theorem selfAdjoint_inner (T:H(I) →L[ℂ] H(I)) (h : T.adjoint=T) (x y:H(I)) :
    ⟪x,T y⟫_ℂ = (starRingEnd ℂ) ⟪y,T x⟫_ℂ := by
  rw [inner_conj_symm, ← ContinuousLinearMap.adjoint_inner_right, h]

theorem selfAdjoint_of_entry (T : H(I) →L[ℂ] H(I))
    (h : ∀ x y, ⟪e x,T (e y)⟫_ℂ = (starRingEnd ℂ) ⟪e y,T (e x)⟫_ℂ) :
    T.adjoint=T := by
  apply clm_ext_e
  intro y
  ext x
  calc
    (T.adjoint (e y)) x = ⟪e x,T.adjoint (e y)⟫_ℂ := (inner_e _ _).symm
    _ = ⟪T (e x),e y⟫_ℂ := ContinuousLinearMap.adjoint_inner_right T _ _
    _ = (starRingEnd ℂ) ⟪e y,T (e x)⟫_ℂ := (inner_conj_symm _ _).symm
    _ = ⟪e x,T (e y)⟫_ℂ := (h x y).symm
    _ = (T (e y)) x := inner_e _ _

theorem unitaryConj_selfAdjoint (U : H(I) ≃ₗᵢ[ℂ] H(C))
    (T : H(I) →L[ℂ] H(I)) (h : T.adjoint=T) :
    (unitaryConj U T).adjoint = unitaryConj U T := by
  apply selfAdjoint_of_entry
  intro x y
  simp only [unitaryConj_inner]
  exact selfAdjoint_inner T h _ _

theorem localAmp_selfAdjoint (T : H(I) →L[ℂ] H(I)) (h : T.adjoint=T) :
    (localAmp (G:=G) T).adjoint = localAmp (G:=G) T := by
  apply selfAdjoint_of_entry
  intro x y
  simp only [localAmp_entry]
  by_cases hxy : x.2=y.2
  · rw [if_pos hxy,if_pos hxy.symm]
    exact selfAdjoint_inner T h _ _
  · rw [if_neg hxy,if_neg (Ne.symm hxy),map_zero]

theorem localAmp_e (T : H(I) →L[ℂ] H(I)) (x y:I) (g:G)
    (h : T (e x)=e y) : localAmp T (e (x,g)) = e (y,g) := by
  ext z
  rw [← inner_e z,localAmp_entry,h,e_inner,← inner_e z,e_inner]
  rcases z with ⟨a,b⟩
  simp only [Prod.mk.injEq]
  by_cases hbg : b=g <;> simp [hbg]

theorem unitaryConj_id (U : H(I) ≃ₗᵢ[ℂ] H(C)) :
    unitaryConj U (1 : H(I) →L[ℂ] H(I)) = 1 := by
  ext x j
  simp [unitaryConj_apply]

theorem localAmp_id :
    localAmp (G:=G) (1 : H(I) →L[ℂ] H(I)) = 1 := by
  apply clm_ext_e
  rintro ⟨x,g⟩
  exact localAmp_e 1 x x g rfl

theorem localHSWordAmp_id (W : H(I × I) ≃ₗᵢ[ℂ] H(C)) :
    localHSWordAmp (G:=G) W (1 : H(I) →L[ℂ] H(I)) = 1 := by
  rw [localHSWordAmp,localAmp_id,unitaryConj_id,localAmp_id]

theorem localHSWordAmp_selfAdjoint (W : H(I × I) ≃ₗᵢ[ℂ] H(C))
    (T : H(I) →L[ℂ] H(I)) (h : T.adjoint=T) :
    (localHSWordAmp (G:=G) W T).adjoint = localHSWordAmp (G:=G) W T :=
  localAmp_selfAdjoint _ (unitaryConj_selfAdjoint _ _ (localAmp_selfAdjoint _ h))

theorem localHSWordAmp_e [Fintype I] (W : H(I × I) ≃ₗᵢ[ℂ] H(C))
    (T : H(I) →L[ℂ] H(I)) (x y:C)
    (h0 : W (rowMatrixHS (1 : H(I) →L[ℂ] H(I))) = e x)
    (h1 : W (rowMatrixHS T) = e y) (g:G) :
    localHSWordAmp W T (e (x,g)) = e (y,g) := by
  apply localAmp_e
  rw [←h0,unitaryConj_apply,LinearIsometryEquiv.symm_apply_apply,localAmp_rowMatrixHS]
  simpa using h1

end HSWord

#print axioms globalHSWordAmp_polynomial_norm
#print axioms localAmp_rowMatrixHS
#print axioms localHSWordAmp_selfAdjoint
#print axioms localHSWordAmp_e
#print axioms unitaryConj_norm
#print axioms globalAmp_norm
#print axioms globalAmp_polynomial_norm
#print axioms globalAmp_factorized
#print axioms globalAmp_changed_basis_polynomial_norm
end
end QuditGlobalMatrixNorm
