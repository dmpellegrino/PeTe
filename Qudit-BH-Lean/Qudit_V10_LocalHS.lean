/- Normalized Hilbert-Schmidt basis change for Lemma 6.1. -/
import Qudit_V10_MatrixLeft
import Qudit_V10_TensorIsometry

open scoped BigOperators InnerProductSpace InnerProduct
namespace QuditLocalHS
open Classical QuditAmplification QuditMatrixLeft QuditLemma61
noncomputable section

variable {κ A : Type*} [Fintype κ]
local notation "L(" I ")" => Sum2 I ℂ
local notation "Op(" I ")" => (L(I) →L[ℂ] L(I))

def normalizedTrace (T : Op(κ)) : ℂ :=
    (1 / (Fintype.card κ : ℂ)) * ∑ i, T (col i) i

theorem scale_conj_mul [Nonempty κ] :
    star (scale κ) * scale κ = 1 / (Fintype.card κ : ℂ) := by
  change (starRingEnd ℂ) (scale κ) * scale κ = _
  rw [Complex.conj_mul']
  rw [← Complex.ofReal_pow, scale_norm_sq]
  push_cast
  rfl

theorem col_eq_e (i : κ) : col i = e i := by
  ext j
  by_cases h : j=i <;> simp [col,e,lp.single_apply,h]

theorem matrixHS_inner [Nonempty κ] (X Y : Op(κ)) :
    ⟪matrixHS X, matrixHS Y⟫_ℂ = normalizedTrace (X† ∘L Y) := by
  rw [lp.inner_eq_tsum, tsum_fintype, Fintype.sum_prod_type]
  unfold normalizedTrace
  trans (1 / (Fintype.card κ : ℂ)) * ∑ i : κ, ∑ j : κ, star (X (col i) j) * Y (col i) j
  · rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    simp only [matrixHS_apply, RCLike.inner_apply, map_mul, starRingEnd_apply]
    rw [← scale_conj_mul (κ := κ)]
    ring
  · congr 1
    apply Finset.sum_congr rfl
    intro i hi
    rw [col_eq_e]
    change _ = ((X†) (Y (e i))) i
    rw [← inner_e i ((X†) (Y (e i)))]
    rw [ContinuousLinearMap.adjoint_inner_right, lp.inner_eq_tsum, tsum_fintype]
    simp only [RCLike.inner_apply, starRingEnd_apply, mul_comm]

/-- Row-major ordering used in the global tensor amplification model. -/
def rowMatrixHS (X : Op(κ)) : L(κ × κ) :=
    liftEquiv (Equiv.prodComm κ κ) (matrixHS X)

theorem rowMatrixHS_inner [Nonempty κ] (X Y : Op(κ)) :
    ⟪rowMatrixHS X,rowMatrixHS Y⟫_ℂ = normalizedTrace (X† ∘L Y) := by
  unfold rowMatrixHS
  rw [LinearIsometryEquiv.inner_map_map, matrixHS_inner]

/-- The HS basis vectors form an orthonormal family provided their
    normalized matrix traces satisfy exactly the original orthogonality. -/
theorem matrixHS_orthonormal [Nonempty κ] (X : Option A → Op(κ))
    (horth : ∀ i j, normalizedTrace ((X i)† ∘L X j) = if i=j then 1 else 0) :
    Orthonormal ℂ (fun i => matrixHS (X i)) := by
  rw [orthonormal_iff_ite]
  intro i j
  rw [matrixHS_inner]
  exact horth i j

theorem rowMatrixHS_orthonormal [Nonempty κ] (X : Option A → Op(κ))
    (horth : ∀ i j, normalizedTrace ((X i)† ∘L X j) = if i=j then 1 else 0) :
    Orthonormal ℂ (fun i => rowMatrixHS (X i)) := by
  rw [orthonormal_iff_ite]
  intro i j
  rw [rowMatrixHS_inner]
  exact horth i j

/-- Any actual orthonormal and spanning family is sent from coordinate
    vectors to its values by a Hilbert-space unitary. -/
def basisIso {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (f : Option A → E) (ho : Orthonormal ℂ f) (hsp : Submodule.span ℂ (Set.range f) = ⊤) :
    L(Option A) ≃ₗᵢ[ℂ] E :=
  (HilbertBasis.mk ho (by
    rw [hsp]
    exact Submodule.le_topologicalClosure _)).repr.symm

@[simp] theorem basisIso_e {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (f : Option A → E) (ho : Orthonormal ℂ f) (hsp : Submodule.span ℂ (Set.range f) = ⊤)
    (i : Option A) : basisIso f ho hsp (e i) = f i := by
  let hb : HilbertBasis (Option A) ℂ E := HilbertBasis.mk ho (by rw [hsp]; exact Submodule.le_topologicalClosure _)
  change hb.repr.symm (e i) = f i
  change hb i = f i
  exact congrFun (HilbertBasis.coe_mk _ _) i

/-- The concrete local basis change to row-major HS coordinates. -/
def matrixBasisIso [Nonempty κ] (X : Option A → Op(κ))
    (horth : ∀ i j, normalizedTrace ((X i)† ∘L X j) = if i=j then 1 else 0)
    (hsp : Submodule.span ℂ (Set.range (fun i => rowMatrixHS (X i))) = ⊤) :
    L(Option A) ≃ₗᵢ[ℂ] L(κ × κ) :=
  basisIso (fun i => rowMatrixHS (X i)) (rowMatrixHS_orthonormal X horth) hsp

@[simp] theorem matrixBasisIso_e [Nonempty κ] (X : Option A → Op(κ))
    (horth : ∀ i j, normalizedTrace ((X i)† ∘L X j) = if i=j then 1 else 0)
    (hsp : Submodule.span ℂ (Set.range (fun i => rowMatrixHS (X i))) = ⊤) (i : Option A) :
    matrixBasisIso X horth hsp (e i) = rowMatrixHS (X i) :=
  basisIso_e _ _ _ i

#print axioms matrixHS_inner
#print axioms rowMatrixHS_inner
#print axioms basisIso_e
#print axioms matrixBasisIso_e

/-- Dimension of the normalized HS space is K², so no separate spanning
    axiom is required when the orthonormal family has exactly that size. -/
def finiteLpEquiv (I : Type*) [Fintype I] : L(I) ≃ₗ[ℂ] (I → ℂ) where
  toFun x := x
  invFun x := ⟨x, memℓp_gen Summable.of_finite⟩
  left_inv x := rfl
  right_inv x := rfl
  map_add' x y := rfl
  map_smul' c x := rfl

theorem finrank_lp (I : Type*) [Fintype I] : Module.finrank ℂ (L(I)) = Fintype.card I := by
  rw [(finiteLpEquiv I).finrank_eq, Module.finrank_fintype_fun_eq_card]

theorem rowMatrixHS_span_of_card [Nonempty κ] [Fintype A] (X : Option A → Op(κ))
    (horth : ∀ i j, normalizedTrace ((X i)† ∘L X j) = if i=j then 1 else 0)
    (hcard : Fintype.card (Option A) = Fintype.card κ * Fintype.card κ) :
    Submodule.span ℂ (Set.range (fun i => rowMatrixHS (X i))) = ⊤ := by
  letI : FiniteDimensional ℂ (L(κ×κ)) := FiniteDimensional.of_surjective
    (finiteLpEquiv (κ×κ)).symm.toLinearMap (finiteLpEquiv (κ×κ)).symm.surjective
  apply (rowMatrixHS_orthonormal X horth).linearIndependent.span_eq_top_of_card_eq_finrank
  rw [finrank_lp, Fintype.card_prod]
  exact hcard

def matrixBasisIsoOfCard [Nonempty κ] [Fintype A] (X : Option A → Op(κ))
    (horth : ∀ i j, normalizedTrace ((X i)† ∘L X j) = if i=j then 1 else 0)
    (hcard : Fintype.card (Option A) = Fintype.card κ * Fintype.card κ) :
    L(Option A) ≃ₗᵢ[ℂ] L(κ × κ) :=
  matrixBasisIso X horth (rowMatrixHS_span_of_card X horth hcard)

@[simp] theorem matrixBasisIsoOfCard_e [Nonempty κ] [Fintype A] (X : Option A → Op(κ))
    (horth : ∀ i j, normalizedTrace ((X i)† ∘L X j) = if i=j then 1 else 0)
    (hcard : Fintype.card (Option A) = Fintype.card κ * Fintype.card κ) (i : Option A) :
    matrixBasisIsoOfCard X horth hcard (e i) = rowMatrixHS (X i) :=
  matrixBasisIso_e _ _ _ _

#print axioms rowMatrixHS_span_of_card
#print axioms matrixBasisIsoOfCard_e
end
end QuditLocalHS
