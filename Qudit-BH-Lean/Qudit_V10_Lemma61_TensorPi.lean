/- Realization of finite tensor products on ℓ² of configurations. -/
import Qudit_V10_TensorTwo

open scoped BigOperators InnerProductSpace InnerProduct
namespace QuditTensorPi
noncomputable section
open Classical QuditLemma61 QuditAmplification QuditTensorTwo

local notation "ℓ²(" I ")" => Sum2 I ℂ

variable {I J : Type*}

@[simp] theorem reindex_e (p : I ≃ J) (i : I) : reindex p (e i) = e (p i) :=
  liftEquiv_e _ _

def transport (p : I ≃ J) (T : ℓ²(J) →L[ℂ] ℓ²(J)) : ℓ²(I) →L[ℂ] ℓ²(I) :=
  reindex p.symm ∘L (T ∘L reindex p)

theorem transport_entry (p : I ≃ J) (T : ℓ²(J) →L[ℂ] ℓ²(J)) (x y : I) :
    ⟪e x,transport p T (e y)⟫_ℂ = ⟪e (p x),T (e (p y))⟫_ℂ := by
  simp [inner_e,transport,ContinuousLinearMap.comp_apply]

universe u v
variable (I : Type v)

def HasTensor (ν : Type u) [Fintype ν] : Prop :=
  ∀ Ts : ν → ℓ²(I) →L[ℂ] ℓ²(I), ∃ T : ℓ²(ν → I) →L[ℂ] ℓ²(ν → I),
    ∀ x y : ν → I, ⟪e x,T (e y)⟫_ℂ = ∏ j, ⟪e (x j),Ts j (e (y j))⟫_ℂ

theorem tensorPi_exists_of_equiv (α β : Type u) [Fintype β] (p : α ≃ β)
    (h : @HasTensor I α (Fintype.ofEquiv β p.symm)) :
    HasTensor I β := by
  letI : Fintype α := Fintype.ofEquiv β p.symm
  intro Ts
  obtain ⟨T,hT⟩ := h (Ts ∘ p)
  let q : (β → I) ≃ (α → I) := Equiv.arrowCongr p.symm (Equiv.refl I)
  refine ⟨transport q T, ?_⟩
  intro x y
  rw [transport_entry,hT]
  exact Fintype.prod_equiv p _ _ (fun j => rfl)

theorem tensorPi_exists_empty : HasTensor I PEmpty := by
  intro Ts
  refine ⟨1,?_⟩
  intro x y
  have h : x = y := funext (fun v => PEmpty.elim v)
  subst y
  simp [e_inner]

theorem tensorPi_exists_option (ν : Type u) [Fintype ν] (h : HasTensor I ν) :
    HasTensor I (Option ν) := by
  intro Ts
  obtain ⟨T,hT⟩ := h (fun j => Ts (some j))
  let q : (Option ν → I) ≃ I × (ν → I) := Equiv.piOptionEquivProd
  refine ⟨transport q (tensor₂ (Ts none) T),?_⟩
  intro x y
  rw [transport_entry]
  change ⟪e (x none,fun j => x (some j)),tensor₂ (Ts none) T (e (y none,fun j => y (some j)))⟫_ℂ = _
  rw [tensor₂_entry,hT,Fintype.prod_option]

theorem tensorPi_exists (ν : Type u) [Fintype ν] : HasTensor I ν :=
  Fintype.induction_empty_option (P:=HasTensor I) (tensorPi_exists_of_equiv I)
    (tensorPi_exists_empty I) (tensorPi_exists_option I) ν

end
end QuditTensorPi
#print axioms QuditTensorPi.tensorPi_exists
