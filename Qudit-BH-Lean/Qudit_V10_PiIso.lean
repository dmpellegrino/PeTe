/- Tensor products of Hilbert-coordinate isometric equivalences. -/
import Qudit_V10_Lemma61_TensorPi
import Qudit_V10_TensorIsometry
open scoped BigOperators InnerProductSpace
namespace QuditPiIso
open Classical QuditLemma61 QuditAmplification QuditTensorTwo QuditTensorPi QuditTensorIsometry
noncomputable section
local notation "H(" I ")" => Sum2 I ℂ
variable {I J I' J' : Type*}
def isoCLM (p : H(I) ≃ₗᵢ[ℂ] H(J)) : H(I) →L[ℂ] H(J) :=
  p.toContinuousLinearEquiv.toContinuousLinearMap
@[simp] theorem isoCLM_apply (p : H(I) ≃ₗᵢ[ℂ] H(J)) (x : H(I)) : isoCLM p x = p x := rfl
theorem isoCLM_inv (p : H(I) ≃ₗᵢ[ℂ] H(J)) :
    (isoCLM p.symm).comp (isoCLM p) = 1 := by
  ext x
  simp [isoCLM]
def tensor₂Iso (p : H(I) ≃ₗᵢ[ℂ] H(I')) (q : H(J) ≃ₗᵢ[ℂ] H(J')) :
    H(I × J) ≃ₗᵢ[ℂ] H(I' × J') :=
  LinearIsometryEquiv.ofSurjective
    { toLinearMap := (tensor₂ (isoCLM p) (isoCLM q)).toLinearMap
      norm_map' := tensor₂_norm_map _ _ (fun x => p.norm_map x) (fun y => q.norm_map y) }
    (by
      intro y
      refine ⟨tensor₂ (isoCLM p.symm) (isoCLM q.symm) y, ?_⟩
      change tensor₂ (isoCLM p) (isoCLM q) (tensor₂ (isoCLM p.symm) (isoCLM q.symm) y) = y
      have h := tensor₂_comp (isoCLM p.symm) (isoCLM q.symm) (isoCLM p) (isoCLM q)
      have hp : (isoCLM p).comp (isoCLM p.symm) = 1 := by ext z; simp [isoCLM]
      have hq : (isoCLM q).comp (isoCLM q.symm) = 1 := by ext z; simp [isoCLM]
      rw [hp, hq, tensor₂_id] at h
      exact DFunLike.congr_fun h y)
@[simp] theorem tensor₂Iso_apply (p : H(I) ≃ₗᵢ[ℂ] H(I')) (q : H(J) ≃ₗᵢ[ℂ] H(J')) (x : H(I × J)) :
    tensor₂Iso p q x = tensor₂ (isoCLM p) (isoCLM q) x := rfl
theorem tensor₂Iso_entry (p : H(I) ≃ₗᵢ[ℂ] H(I')) (q : H(J) ≃ₗᵢ[ℂ] H(J'))
    (i : I) (j : J) (k : I') (l : J') :
    ⟪e (k,l), tensor₂Iso p q (e (i,j))⟫_ℂ =
      ⟪e k, p (e i)⟫_ℂ * ⟪e l, q (e j)⟫_ℂ := by
  rw [tensor₂Iso_apply, tensor₂_entry]
  rfl
end
end QuditPiIso
namespace QuditPiIso
open Classical QuditLemma61 QuditAmplification QuditTensorTwo QuditTensorPi QuditTensorIsometry
noncomputable section
local notation "H(" I ")" => Sum2 I ℂ
variable {X X' Y Y' : Type*}
def transportIso (p : X ≃ X') (q : Y ≃ Y') (U : H(X') ≃ₗᵢ[ℂ] H(Y')) :
    H(X) ≃ₗᵢ[ℂ] H(Y) :=
  (liftEquiv p).trans (U.trans (liftEquiv q.symm))
theorem transportIso_entry (p : X ≃ X') (q : Y ≃ Y') (U : H(X') ≃ₗᵢ[ℂ] H(Y')) (x : X) (y : Y) :
    ⟪e y, transportIso p q U (e x)⟫_ℂ = ⟪e (q y), U (e (p x))⟫_ℂ := by
  simp [transportIso, inner_e, liftEquiv_coord]

universe u v w
variable (I : Type v) (J : Type w)
def HasPiIso (ν : Type u) [Fintype ν] : Prop :=
  ∀ Ws : ν → H(I) ≃ₗᵢ[ℂ] H(J), ∃ U : H(ν → I) ≃ₗᵢ[ℂ] H(ν → J),
    ∀ x : ν → I, ∀ y : ν → J, ⟪e y,U (e x)⟫_ℂ = ∏ j, ⟪e (y j),Ws j (e (x j))⟫_ℂ

theorem piIso_equiv (α β : Type u) [Fintype β] (p : α ≃ β)
    (h : @HasPiIso I J α (Fintype.ofEquiv β p.symm)) : HasPiIso I J β := by
  letI : Fintype α := Fintype.ofEquiv β p.symm
  intro Ws
  obtain ⟨U,hU⟩ := h (Ws ∘ p)
  let qi : (β → I) ≃ (α → I) := Equiv.arrowCongr p.symm (Equiv.refl I)
  let qj : (β → J) ≃ (α → J) := Equiv.arrowCongr p.symm (Equiv.refl J)
  refine ⟨transportIso qi qj U,?_⟩
  intro x y
  rw [transportIso_entry,hU]
  exact Fintype.prod_equiv p _ _ (fun j => rfl)

theorem piIso_empty : HasPiIso I J PEmpty := by
  intro Ws
  let p : (PEmpty → I) ≃ (PEmpty → J) :=
    ⟨fun _ v => PEmpty.elim v, fun _ v => PEmpty.elim v,
      fun _ => funext (fun v => PEmpty.elim v), fun _ => funext (fun v => PEmpty.elim v)⟩
  refine ⟨liftEquiv p,?_⟩
  intro x y
  have h : y = p x := funext (fun v => PEmpty.elim v)
  subst y
  simp [liftEquiv_e,e_inner]

theorem piIso_option (ν : Type u) [Fintype ν] (h : HasPiIso I J ν) :
    HasPiIso I J (Option ν) := by
  intro Ws
  obtain ⟨U,hU⟩ := h (fun j => Ws (some j))
  let qi : (Option ν → I) ≃ I × (ν → I) := Equiv.piOptionEquivProd
  let qj : (Option ν → J) ≃ J × (ν → J) := Equiv.piOptionEquivProd
  refine ⟨transportIso qi qj (tensor₂Iso (Ws none) U),?_⟩
  intro x y
  rw [transportIso_entry]
  change ⟪e (y none,fun j => y (some j)),tensor₂Iso (Ws none) U (e (x none,fun j => x (some j)))⟫_ℂ = _
  rw [tensor₂Iso_entry,hU,Fintype.prod_option]

theorem piIso_exists (ν : Type u) [Fintype ν] : HasPiIso I J ν :=
  Fintype.induction_empty_option (P:=HasPiIso I J) (piIso_equiv I J)
    (piIso_empty I J) (piIso_option I J) ν
end
end QuditPiIso
#print axioms QuditPiIso.tensor₂Iso_entry
#print axioms QuditPiIso.piIso_exists
