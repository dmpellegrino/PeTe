/- Actual tensor products of two bounded operators on scalar Hilbert sums. -/
import Qudit_V10_Amplification
import Qudit_V10_Lemma61
open scoped BigOperators InnerProductSpace
namespace QuditTensorTwo
open Classical QuditAmplification QuditLemma61
noncomputable section
local notation "H(" I ")" => Sum2 I ℂ
variable {I J I' J' : Type*}
theorem liftEquiv_coord (p : I ≃ J) (f : H(I)) (j : J) :
    liftEquiv p f j = f (p.symm j) := by
  calc
    _ = ⟪e j, liftEquiv p f⟫_ℂ := (inner_e _ _).symm
    _ = ⟪liftEquiv p (e (p.symm j)), liftEquiv p f⟫_ℂ := by rw [liftEquiv_e, p.apply_symm_apply]
    _ = ⟪e (p.symm j), f⟫_ℂ := (liftEquiv p).inner_map_map _ _
    _ = _ := inner_e _ _

theorem row_basis (i : I) (j : J) (k : I) :
    row (e (i,j)) k = if k = i then e j else 0 := by
  ext l
  by_cases hk : k = i <;> by_cases hl : l = j <;> simp_all [e, row_apply, lp.single_apply, Prod.ext_iff]

theorem flatAmp_basis (S : H(J) →L[ℂ] H(J')) (i : I) (j : J) (k : I) (l : J') :
    flatAmp S (e (i,j)) (k,l) = if k = i then S (e j) l else 0 := by
  rw [flatAmp_apply, row_basis]
  split <;> simp

def reindex (p : I ≃ J) : H(I) →L[ℂ] H(J) :=
  (liftEquiv p).toContinuousLinearEquiv.toContinuousLinearMap
@[simp] theorem reindex_coord (p : I ≃ J) (f : H(I)) (j : J) :
    reindex p f j = f (p.symm j) := liftEquiv_coord p f j

def tensor₂ (T : H(I) →L[ℂ] H(I')) (S : H(J) →L[ℂ] H(J')) :
    H(I × J) →L[ℂ] H(I' × J') :=
  (reindex (Equiv.prodComm J' I')).comp
    ((flatAmp T).comp ((reindex (Equiv.prodComm I J')).comp (flatAmp S)))

theorem swapped_row_basis (S : H(J) →L[ℂ] H(J')) (i : I) (j : J) (l : J') :
    row (reindex (Equiv.prodComm I J') (flatAmp S (e (i,j)))) l = (S (e j) l) • e i := by
  ext k
  rw [row_apply, reindex_coord]
  change flatAmp S (e (i,j)) (k,l) = _
  rw [flatAmp_basis]
  by_cases hk : k = i <;> simp_all [e, lp.single_apply, lp.coeFn_smul]

theorem tensor₂_coord (T : H(I) →L[ℂ] H(I')) (S : H(J) →L[ℂ] H(J'))
    (i : I) (j : J) (k : I') (l : J') :
    tensor₂ T S (e (i,j)) (k,l) = T (e i) k * S (e j) l := by
  simp only [tensor₂, ContinuousLinearMap.comp_apply, reindex_coord]
  change flatAmp T (reindex (Equiv.prodComm I J') (flatAmp S (e (i,j)))) (l,k) = _
  rw [flatAmp_apply, swapped_row_basis, map_smul]
  change S (e j) l * T (e i) k = _
  ring

theorem tensor₂_entry (T : H(I) →L[ℂ] H(I')) (S : H(J) →L[ℂ] H(J'))
    (i : I) (j : J) (k : I') (l : J') :
    ⟪e (k,l), tensor₂ T S (e (i,j))⟫_ℂ = ⟪e k, T (e i)⟫_ℂ * ⟪e l, S (e j)⟫_ℂ := by
  simp only [inner_e, tensor₂_coord]
end
end QuditTensorTwo
#print axioms QuditTensorTwo.tensor₂_entry
