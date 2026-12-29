/- Concrete normalized ptrace trace on finite product-coordinate Hilbert spaces. -/
import Qudit_V10_GlobalMatrixNorm
import Qudit_V10_BlockReduction
open scoped BigOperators InnerProductSpace
namespace QuditPartialTrace
open Classical QuditAmplification QuditLemma61 QuditTensorTwo QuditGlobalMatrixNorm
noncomputable section
variable {I J : Type*}
local notation "H(" I ")" => Sum2 I ℂ
local notation "Op(" I ")" => H(I) →L[ℂ] H(I)

def insertRow (i : I) : H(J) →L[ℂ] H(I × J) :=
  let L : H(J) →ₗ[ℂ] H(I × J) :=
    { toFun := fun x => fubini.symm (lp.single 2 i x)
      map_add' := by intro x y; simp [lp.single_add]
      map_smul' := by intro c x; simp [lp.single_smul] }
  L.mkContinuous 1 (by
    intro x
    change ‖fubini.symm (lp.single 2 i x)‖ ≤ 1 * ‖x‖
    rw [LinearIsometryEquiv.norm_map, lp.norm_single (by norm_num : (0:ENNReal)<2), one_mul])

@[simp] theorem insertRow_norm (i : I) (x : H(J)) : ‖insertRow i x‖ = ‖x‖ := by
  change ‖fubini.symm (lp.single 2 i x)‖ = _
  rw [LinearIsometryEquiv.norm_map, lp.norm_single (by norm_num : (0:ENNReal)<2)]

def readRow (i : I) : H(I × J) →L[ℂ] H(J) :=
  let L : H(I × J) →ₗ[ℂ] H(J) :=
    { toFun := fun x => row x i
      map_add' := by intro x y; ext j; simp [row_apply,lp.coeFn_add]
      map_smul' := by intro c x; ext j; simp [row_apply,lp.coeFn_smul] }
  L.mkContinuous 1 (by
    intro x
    change ‖row x i‖ ≤ 1 * ‖x‖
    rw [one_mul]
    simpa only [fubini_apply, LinearIsometryEquiv.norm_map] using
      lp.norm_apply_le_norm (by norm_num : (2:ENNReal) ≠ 0) (fubini x) i)

theorem readRow_le (i : I) (x : H(I × J)) : ‖readRow i x‖ ≤ ‖x‖ := by
  change ‖row x i‖ ≤ ‖x‖
  simpa only [fubini_apply,LinearIsometryEquiv.norm_map] using
    lp.norm_apply_le_norm (by norm_num : (2:ENNReal) ≠ 0) (fubini x) i

theorem insertRow_e (i : I) (j : J) : insertRow i (e j) = e (i,j) := by
  change fubini.symm (lp.single 2 i (e j)) = e (i,j)
  change fubini.symm (lp.single 2 i (lp.single 2 j (1:ℂ))) = e (i,j)
  rw [← fubini_single, LinearIsometryEquiv.symm_apply_apply]
  ext x
  by_cases hx : x = (i,j) <;> simp [e, lp.single_apply,hx]

def compression (T : Op(I × J)) (i : I) : Op(J) :=
  (readRow i).comp (T.comp (insertRow i))

theorem compression_norm (T : Op(I × J)) (i : I) : ‖compression T i‖ ≤ ‖T‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro x
  change ‖readRow i (T (insertRow i x))‖ ≤ ‖T‖ * ‖x‖
  exact (readRow_le i _).trans (by simpa using T.le_opNorm (insertRow i x))

variable [Fintype I] [Nonempty I]

def ptrace (T : Op(I × J)) : Op(J) :=
  (Fintype.card I : ℂ)⁻¹ • ∑ i, compression T i

theorem partial_norm (T : Op(I × J)) : ‖ptrace T‖ ≤ ‖T‖ := by
  have hcard : 0 < (Fintype.card I : ℝ) := by exact_mod_cast Fintype.card_pos
  unfold ptrace
  calc
    _ ≤ (Fintype.card I : ℝ)⁻¹ * ‖∑ i, compression T i‖ := by
      simpa only [norm_inv, Complex.norm_natCast] using
        (norm_smul_le ((Fintype.card I : ℂ)⁻¹) (∑ i, compression T i))
    _ ≤ (Fintype.card I : ℝ)⁻¹ * ∑ i, ‖compression T i‖ :=
      mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr hcard.le)
    _ ≤ (Fintype.card I : ℝ)⁻¹ * ∑ _i : I, ‖T‖ :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun i _ => compression_norm T i))
        (inv_nonneg.mpr hcard.le)
    _ = _ := by simp [hcard.ne', ← mul_assoc]

def reinserted (T : Op(I × J)) : Op(I × J) := flatAmp (ptrace T)

theorem reinserted_norm (T : Op(I × J)) : ‖reinserted T‖ ≤ ‖T‖ := by
  rw [reinserted,flatAmp_norm_eq]
  exact partial_norm T

def normalizedTrace (X : Op(I)) : ℂ :=
  (Fintype.card I : ℂ)⁻¹ * ∑ i, X (e i) i

theorem compression_tensor (X : Op(I)) (Y : Op(J)) (i : I) :
    compression (tensor₂ X Y) i = (X (e i) i) • Y := by
  apply clm_ext_e
  intro j
  ext k
  change readRow i (tensor₂ X Y (insertRow i (e j))) k = _
  rw [insertRow_e]
  change tensor₂ X Y (e (i,j)) (i,k) = _
  rw [tensor₂_coord]
  rfl

theorem partial_tensor (X : Op(I)) (Y : Op(J)) :
    ptrace (tensor₂ X Y) = normalizedTrace X • Y := by
  unfold ptrace normalizedTrace
  simp_rw [compression_tensor, ← Finset.sum_smul]
  rw [smul_smul]

theorem reinserted_tensor_zero (X : Op(I)) (Y : Op(J)) (h : normalizedTrace X = 0) :
    reinserted (tensor₂ X Y) = 0 := by
  rw [reinserted, partial_tensor, h, zero_smul, flatAmp_zero]

theorem normalizedTrace_one : normalizedTrace (1 : Op(I)) = 1 := by
  have hcard : (Fintype.card I : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp [normalizedTrace, e, lp.single_apply,hcard]

theorem reinserted_tensor_one (Y : Op(J)) :
    reinserted (tensor₂ (1 : Op(I)) Y) = tensor₂ (1 : Op(I)) Y := by
  rw [reinserted, partial_tensor, normalizedTrace_one, one_smul]
  apply clm_ext_e
  intro x
  rcases x with ⟨i,j⟩
  ext ⟨k,l⟩
  rw [tensor₂_coord,flatAmp_basis]
  by_cases h : k=i <;> simp [e,lp.single_apply,h]

#print axioms partial_norm
#print axioms reinserted_norm
#print axioms reinserted_tensor_zero
#print axioms reinserted_tensor_one
end
end QuditPartialTrace
