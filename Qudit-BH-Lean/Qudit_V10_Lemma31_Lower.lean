/- Expected HS lower bound with the two independent sign families. -/
import Qudit_V10_Lemma31_HS
import Qudit_V10_Lemma23
open scoped BigOperators InnerProductSpace
open Finset
namespace QuditLemma31.Lower
noncomputable section
open Classical QuditLemma61 QuditAmplification QuditMatrixLeft QuditLemma31.HS
local notation "H(" I ")" => Sum2 I ℂ
local notation "Op(" I ")" => (H(I) →L[ℂ] H(I))
set_option maxHeartbeats 1000000
variable {κ ν J : Type*} [Fintype κ] [Nonempty κ] [Fintype ν] [Fintype J] [Nonempty J]

def reduced (Z : ν→κ→κ→Op(J)) (eps del : (ν×κ)→Bool) : Op(J) :=
  ∑ v, ∑ p, ∑ q, (scale κ * ((QuditLemma23.sgn (eps (v,p)) *
      QuditLemma23.sgn (del (v,q)) : ℝ) : ℂ)) • Z v p q

theorem matrixHS_smul (c : ℂ) (T : Op(J)) : matrixHS (c • T) = c • matrixHS T := by
  ext ⟨i,j⟩
  simp [matrixHS_apply,ContinuousLinearMap.smul_apply,lp.coeFn_smul,mul_left_comm]

def arr (Z : ν→κ→κ→Op(J)) (i j : ν×κ) : H(J×J) :=
  if i.1=j.1 then scale κ • matrixHS (Z i.1 i.2 j.2) else 0

theorem arr_norm_sq (Z : ν→κ→κ→Op(J)) :
    ∑ i : ν×κ, ∑ j : ν×κ, ‖arr Z i j‖^2 =
      (1/(Fintype.card κ : ℝ)) * ∑ v, ∑ p, ∑ q, ‖matrixHS (Z v p q)‖^2 := by
  simp only [Fintype.sum_prod_type,arr]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro v hv
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p hp
  rw [Finset.sum_eq_single v]
  · simp [norm_smul,mul_pow,scale_norm_sq,Finset.mul_sum]
  · intro w hw hne
    simp [hne.symm]
  · simp

theorem arr_series (Z : ν→κ→κ→Op(J)) (eps del : (ν×κ)→Bool) :
    matrixHS (reduced Z eps del) = ∑ i : ν×κ, ∑ j : ν×κ,
      (QuditLemma23.sgn (eps i) * QuditLemma23.sgn (del j)) • arr Z i j := by
  simp_rw [reduced,matrixHS_sum,matrixHS_smul,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro v hv
  apply Finset.sum_congr rfl
  intro p hp
  rw [Finset.sum_eq_single v]
  · apply Finset.sum_congr rfl
    intro q hq
    simp only [arr,if_pos rfl,if_true]
    let r : ℝ := QuditLemma23.sgn (eps (v,p)) * QuditLemma23.sgn (del (v,q))
    change (scale κ * (r:ℂ)) • matrixHS (Z v p q) = r • (scale κ • matrixHS (Z v p q))
    rw [← IsScalarTower.algebraMap_smul ℂ r (scale κ • matrixHS (Z v p q)),smul_smul]
    change (scale κ * (r:ℂ)) • matrixHS (Z v p q) = ((r:ℂ)*scale κ) • matrixHS (Z v p q)
    rw [mul_comm]
  · intro w hw hne
    simp [arr,hne.symm]
  · simp

theorem expected_lower (Z : ν→κ→κ→Op(J)) (hZ : ∀ v,∑ p,Z v p p = 0) :
    ‖matrixHS (∑ v,block v (Z v))‖ / 3 ≤
      (𝔼 eps : (ν×κ)→Bool, 𝔼 del : (ν×κ)→Bool, ‖matrixHS (reduced Z eps del)‖) := by
  have h := QuditLemma23.twoFamily_lower_complex (arr Z)
  rw [arr_norm_sq,← total_HS Z hZ,Real.sqrt_sq (norm_nonneg _)] at h
  simp_rw [← arr_series] at h
  convert h using 1
  congr 1
  · ext i
    simp
  · funext eps
    congr 1
    ext i
    simp

end
end QuditLemma31.Lower
#print axioms QuditLemma31.Lower.expected_lower
