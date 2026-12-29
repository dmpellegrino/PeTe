/- Hermitian local bases via the fixed real subspace of conjugate transpose. -/
import Qudit_V10_MainIntegrationBasis
open scoped BigOperators InnerProductSpace InnerProduct
open Classical QuditAmplification QuditMatrixLeft QuditLocalHS
open QuditLemma31.HS QuditLemma61
namespace QuditMainIntegration
noncomputable section
attribute [local instance 10000] decEqUniform
set_option maxHeartbeats 500000
set_option linter.unusedSectionVars false
variable {κ : Type*} [Fintype κ] [Nonempty κ]
abbrev HVec (κ : Type*) := Sum2 (κ×κ) ℂ

def adjVec (z : HVec κ) : HVec κ :=
  (finiteLpEquiv (κ×κ)).symm (fun p => star (z (p.2,p.1)))

theorem adjVec_apply (z : HVec κ) (i j : κ) :
    adjVec z (i,j) = star (z (j,i)) := by rfl

theorem adjVec_add (z w : HVec κ) : adjVec (z+w) = adjVec z + adjVec w := by
  ext ⟨i,j⟩
  simp [adjVec_apply,lp.coeFn_add]

theorem adjVec_sub (z w : HVec κ) : adjVec (z-w) = adjVec z - adjVec w := by
  ext ⟨i,j⟩
  simp [adjVec_apply,lp.coeFn_sub]

theorem adjVec_smul (a : ℂ) (z : HVec κ) :
    adjVec (a • z) = star a • adjVec z := by
  ext ⟨i,j⟩
  simp [adjVec_apply,lp.coeFn_smul]

theorem adjVec_involution (z : HVec κ) : adjVec (adjVec z) = z := by
  ext ⟨i,j⟩
  simp only [adjVec_apply,star_star]

theorem adjVec_zero : adjVec (0 : HVec κ) = 0 := by
  ext ⟨i,j⟩
  simp [adjVec_apply]

def hermVec (κ : Type*) [Fintype κ] [Nonempty κ] : Submodule ℝ (HVec κ) where
  carrier := {z | adjVec z = z}
  zero_mem' := adjVec_zero
  add_mem' := by
    intro z w hz hw
    change adjVec z = z at hz
    change adjVec w = w at hw
    change adjVec (z+w) = z+w
    rw [adjVec_add,hz,hw]
  smul_mem' := by
    intro a z hz
    change adjVec z = z at hz
    change adjVec ((a:ℂ) • z) = (a:ℂ) • z
    rw [adjVec_smul,hz]
    simp

theorem hermVec_inner_real (z w : hermVec κ) :
    (↑(⟪z.val,w.val⟫_ℂ).re : ℂ) = ⟪z.val,w.val⟫_ℂ := by
  apply Complex.conj_eq_iff_re.mp
  have hz : adjVec z.val = z.val := z.property
  have hw : adjVec w.val = w.val := w.property
  have hzc (i j : κ) : star (z.val (j,i)) = z.val (i,j) := by
    simpa only [adjVec_apply] using congrArg (fun x : HVec κ => x (i,j)) hz
  have hwc (i j : κ) : star (w.val (j,i)) = w.val (i,j) := by
    simpa only [adjVec_apply] using congrArg (fun x : HVec κ => x (i,j)) hw
  rw [lp.inner_eq_tsum,tsum_fintype,map_sum]
  simp only [RCLike.inner_apply,starRingEnd_apply,star_mul,star_star]
  exact Fintype.sum_equiv (Equiv.prodComm κ κ) _ _
    (fun p => by rcases p with ⟨i,j⟩; simp [hzc,← hwc i j,star_star,mul_comm])

theorem adjoint_coord' (T : Op κ) (i j : κ) :
    (T†) (e i) j = star (T (e j) i) := by
  rw [← inner_e,ContinuousLinearMap.adjoint_inner_right,← inner_conj_symm,inner_e]
  rfl

theorem adjVec_matrixHS (T : Op κ) : adjVec (matrixHS T) = matrixHS (T†) := by
  ext ⟨i,j⟩
  simp only [adjVec_apply,matrixHS_apply,col_eq_e,star_mul,adjoint_coord']
  have h : star (scale κ) = scale κ := by simp [scale]
  rw [h,mul_comm]

def vecToOp (z : HVec κ) : Op κ :=
  ∑ p : κ×κ, ((scale κ)⁻¹ * z p) • unit p.2 p.1

theorem matrixHS_vecToOp (z : HVec κ) : matrixHS (vecToOp z) = z := by
  rw [vecToOp,matrixHS_sum]
  simp_rw [QuditMainIntegration.matrixHS_smul]
  ext ⟨i,j⟩
  rw [lp.coeFn_sum]
  simp only [Finset.sum_apply,lp.coeFn_smul,Pi.smul_apply,smul_eq_mul,matrixHS_apply,col_eq_e,unit_coord]
  rw [Finset.sum_eq_single (i,j)]
  · simp only [Prod.fst,Prod.snd,if_pos rfl,mul_one]
    have hs : scale κ ≠ 0 := by
      unfold scale
      exact_mod_cast inv_ne_zero (Real.sqrt_ne_zero'.2 (by exact_mod_cast Fintype.card_pos))
    field_simp
  · intro p _ hp
    rcases p with ⟨p,q⟩
    by_cases h : p=i
    · subst p
      have hq : q≠j := fun he => hp (by subst q; rfl)
      simp [hq]
    · simp [h]
  · simp

theorem vecToOp_selfAdjoint (z : hermVec κ) : (vecToOp z.val)† = vecToOp z.val := by
  apply matrixHS_injective
  rw [← adjVec_matrixHS,matrixHS_vecToOp]
  exact z.property

end
end QuditMainIntegration
#print axioms QuditMainIntegration.hermVec_inner_real
#print axioms QuditMainIntegration.matrixHS_vecToOp
#print axioms QuditMainIntegration.vecToOp_selfAdjoint
