/- Factorized matrix entries are preserved by finite tensor unitary conjugation. -/
import Qudit_V10_Lemma61

open scoped BigOperators InnerProductSpace InnerProduct
namespace QuditPiConj
noncomputable section
open Classical QuditLemma61
local notation "ℓ²(" I ")" => lp (fun _ : I => ℂ) 2

variable {I J K ν : Type*}

theorem finite_basis_sum [Fintype I] (f : ℓ²(I)) : f = ∑ i, f i • e i := by
  apply lp.ext
  funext i
  change f i = _
  simp [e,lp.coeFn_sum,lp.coeFn_smul,lp.single_apply,Finset.sum_ite_eq,eq_comm]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j hj hji
    simp [Pi.single_eq_of_ne hji.symm]
  · simp

theorem comp_coord [Fintype J] (T : ℓ²(I) →L[ℂ] ℓ²(J)) (U : ℓ²(J) →L[ℂ] ℓ²(K))
    (x : K) (y : I) :
    (U.comp T) (e y) x = ∑ z, T (e y) z * U (e z) x := by
  change U (T (e y)) x = _
  calc
    _ = U (∑ z, T (e y) z • e z) x := by rw [← finite_basis_sum (T (e y))]
    _ = _ := by simp [map_sum,map_smul,lp.coeFn_sum,lp.coeFn_smul]

def FactorizedBetween [Fintype ν] (T : ℓ²(ν→I) →L[ℂ] ℓ²(ν→J))
    (Ts : ν → ℓ²(I) →L[ℂ] ℓ²(J)) : Prop :=
  ∀ x y, T (e y) x = ∏ v, Ts v (e (y v)) (x v)

theorem comp_factorized [Fintype ν] [Fintype J] (T : ℓ²(ν→I) →L[ℂ] ℓ²(ν→J))
    (U : ℓ²(ν→J) →L[ℂ] ℓ²(ν→K))
    (Ts : ν→ℓ²(I) →L[ℂ] ℓ²(J))
    (Us : ν→ℓ²(J) →L[ℂ] ℓ²(K))
    (hT : FactorizedBetween T Ts) (hU : FactorizedBetween U Us) :
    FactorizedBetween (U.comp T) (fun v => (Us v).comp (Ts v)) := by
  intro x y
  unfold FactorizedBetween at hT hU
  rw [comp_coord]
  simp_rw [hT,hU,comp_coord,←Finset.prod_mul_distrib]
  exact (Fintype.prod_sum (κ:=fun _ : ν => J)
    (fun v z => Ts v (e (y v)) z * Us v (e z) (x v))).symm

def toCLM (U : ℓ²(I) ≃ₗᵢ[ℂ] ℓ²(J)) : ℓ²(I) →L[ℂ] ℓ²(J) :=
  U.toContinuousLinearEquiv.toContinuousLinearMap

theorem inverse_entry (U : ℓ²(I) ≃ₗᵢ[ℂ] ℓ²(J)) (x : I) (y : J) :
    U.symm (e y) x = (starRingEnd ℂ) (U (e x) y) := by
  rw [←inner_e, ←inner_e y (U (e x)), ← U.inner_map_map, U.apply_symm_apply, inner_conj_symm]

theorem inverse_factorized [Fintype ν] (U : ℓ²(ν→I) ≃ₗᵢ[ℂ] ℓ²(ν→J))
    (Us : ν → ℓ²(I) ≃ₗᵢ[ℂ] ℓ²(J))
    (hU : FactorizedBetween (toCLM U) (fun v => toCLM (Us v))) :
    FactorizedBetween (toCLM U.symm) (fun v => toCLM (Us v).symm) := by
  intro x y
  change U.symm (e y) x = ∏ v, (Us v).symm (e (y v)) (x v)
  rw [inverse_entry]
  have h : U (e x) y = ∏ v, Us v (e (x v)) (y v) := hU y x
  rw [h,map_prod]
  simp_rw [inverse_entry]

def unitaryConj (U : ℓ²(I) ≃ₗᵢ[ℂ] ℓ²(J)) (T : ℓ²(I) →L[ℂ] ℓ²(I)) :
    ℓ²(J) →L[ℂ] ℓ²(J) := (toCLM U).comp (T.comp (toCLM U.symm))

theorem piIso_conj_factorized [Fintype ν] [Fintype I] [Fintype J]
    (U : ℓ²(ν→I) ≃ₗᵢ[ℂ] ℓ²(ν→J))
    (W : ν → ℓ²(I) ≃ₗᵢ[ℂ] ℓ²(J))
    (T : ℓ²(ν→I) →L[ℂ] ℓ²(ν→I))
    (Ts : ν→ℓ²(I) →L[ℂ] ℓ²(I))
    (hU : ∀ x y, U (e y) x = ∏ v, W v (e (y v)) (x v))
    (hT : ∀ x y, ⟪e x,T (e y)⟫_ℂ = ∏ v, ⟪e (x v),Ts v (e (y v))⟫_ℂ) :
    ∀ x y, ⟪e x,unitaryConj U T (e y)⟫_ℂ =
      ∏ v, ⟪e (x v),unitaryConj (W v) (Ts v) (e (y v))⟫_ℂ := by
  have hUF : FactorizedBetween (toCLM U) (fun v => toCLM (W v)) := hU
  have hI := inverse_factorized U W hUF
  have hTF : FactorizedBetween T Ts := by simpa only [inner_e] using hT
  have hC := comp_factorized _ _ _ _ hI hTF
  have hF := comp_factorized _ _ _ _ hC hUF
  simpa only [inner_e] using hF

end
end QuditPiConj
#print axioms QuditPiConj.piIso_conj_factorized
