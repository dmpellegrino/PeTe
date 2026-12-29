import Qudit_V10_TensorTwo
open scoped BigOperators InnerProductSpace
namespace QuditTensorIsometry
open Classical QuditAmplification QuditLemma61 QuditTensorTwo
noncomputable section
local notation "H(" I ")" => Sum2 I ℂ
variable {I J I' J' : Type*}
theorem amp_norm_map {H K : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    [NormedAddCommGroup K] [NormedSpace ℂ K] (T : H →L[ℂ] K)
    (hT : ∀ x, ‖T x‖ = ‖x‖) (f : Sum2 I H) :
    ‖(amp T : Sum2 I H →L[ℂ] Sum2 I K) f‖ = ‖f‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [norm_sq_tsum, norm_sq_tsum]
  simp only [amp_apply, hT]
theorem flatAmp_norm_map (T : H(J) →L[ℂ] H(J')) (hT : ∀ y, ‖T y‖ = ‖y‖)
    (f : H(I × J)) : ‖(flatAmp T : H(I × J) →L[ℂ] H(I × J')) f‖ = ‖f‖ := by
  change ‖fubini.symm (amp T (fubini f))‖ = ‖f‖
  rw [LinearIsometryEquiv.norm_map, amp_norm_map T hT, LinearIsometryEquiv.norm_map]
theorem reindex_norm_map (p : I ≃ J) (x : H(I)) : ‖reindex p x‖ = ‖x‖ :=
  (liftEquiv p).norm_map x
theorem tensor₂_norm_map (T : H(I) →L[ℂ] H(I')) (S : H(J) →L[ℂ] H(J'))
    (hT : ∀ x, ‖T x‖ = ‖x‖) (hS : ∀ y, ‖S y‖ = ‖y‖) (f : H(I × J)) :
    ‖tensor₂ T S f‖ = ‖f‖ := by
  simp only [tensor₂, ContinuousLinearMap.comp_apply, reindex_norm_map, flatAmp_norm_map _ hT, flatAmp_norm_map _ hS]

def pure (x : H(I)) (y : H(J)) : H(I × J) :=
  flatten (⟨fun i => x i • y, memℓp_gen (by
    simp only [ENNReal.toReal_ofNat, Real.rpow_two, norm_smul, mul_pow]
    exact (summable_sq x).mul_right (‖y‖ ^ 2))⟩ : Sum2 I (H(J)))
@[simp] theorem pure_apply (x : H(I)) (y : H(J)) (i : I) (j : J) :
    pure x y (i,j) = x i * y j := rfl
theorem pure_basis (i : I) (j : J) : pure (e i) (e j) = e (i,j) := by
  ext ⟨k,l⟩
  by_cases hk : k = i <;> by_cases hl : l = j <;> simp_all [pure_apply, e, lp.single_apply, Prod.ext_iff]

theorem row_pure (x : H(I)) (y : H(J)) (i : I) : row (pure x y) i = x i • y := by ext j; rfl
theorem amp_pure (S : H(J) →L[ℂ] H(J')) (x : H(I)) (y : H(J)) :
    flatAmp S (pure x y) = pure x (S y) := by
  ext ⟨i,j⟩
  rw [flatAmp_apply, row_pure, map_smul, pure_apply]
  rfl
theorem swap_pure (x : H(I)) (y : H(J)) :
    reindex (Equiv.prodComm I J) (pure x y) = pure y x := by
  ext ⟨j,i⟩
  rw [reindex_coord]
  change pure x y (i,j) = _
  simp [mul_comm]
theorem tensor₂_pure (T : H(I) →L[ℂ] H(I')) (S : H(J) →L[ℂ] H(J'))
    (x : H(I)) (y : H(J)) : tensor₂ T S (pure x y) = pure (T x) (S y) := by
  simp only [tensor₂, ContinuousLinearMap.comp_apply, amp_pure, swap_pure]
theorem tensor₂_comp {I'' J'' : Type*}
    (T : H(I) →L[ℂ] H(I')) (S : H(J) →L[ℂ] H(J'))
    (U : H(I') →L[ℂ] H(I'')) (V : H(J') →L[ℂ] H(J'')) :
    (tensor₂ U V).comp (tensor₂ T S) = tensor₂ (U.comp T) (V.comp S) := by
  apply clm_ext_e
  intro ij
  rcases ij with ⟨i,j⟩
  rw [← pure_basis i j]
  simp only [ContinuousLinearMap.comp_apply, tensor₂_pure]
theorem tensor₂_id :
    tensor₂ (1 : H(I) →L[ℂ] H(I)) (1 : H(J) →L[ℂ] H(J)) = 1 := by
  apply clm_ext_e
  intro ij
  rcases ij with ⟨i,j⟩
  rw [← pure_basis i j, tensor₂_pure]
  rfl

end
end QuditTensorIsometry
#print axioms QuditTensorIsometry.tensor₂_norm_map
#print axioms QuditTensorIsometry.tensor₂_comp
#print axioms QuditTensorIsometry.tensor₂_id
