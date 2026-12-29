/- Lemma 6.1 with its original normalized Hilbert-Schmidt orthonormal basis
   hypotheses. The unitary basis change in the norm comparison is derived. -/
import Qudit_V10_Lemma61_Final
import Qudit_V10_LocalHS
import Qudit_V10_Lemma61_TensorPi
open scoped BigOperators InnerProductSpace InnerProduct
namespace QuditLemma61.TraceBasis
noncomputable section
open Classical QuditLemma61 QuditLemma61.Stage2 QuditLemma61.Stage3 QuditLemma61.Final
local notation "ℓ²(" I ")" => lp (fun _ : I => ℂ) 2

variable {A κ ν L I : Type*} [Fintype κ] [Nonempty κ] [Fintype A] [Fintype ν] [Fintype L]
set_option maxHeartbeats 1000000

theorem lemma61_trace_basis (t : Finset I) (a : I → ℂ) (S : I→ν→Option A)
    (block : ν→L) (X : Option A → ℓ²(κ) →L[ℂ] ℓ²(κ))
    (hX0 : X none = 1)
    (horth : ∀ i j, QuditLocalHS.normalizedTrace ((X i)† ∘L X j) = if i=j then 1 else 0)
    (hsp : Submodule.span ℂ (Set.range (fun i => QuditLocalHS.rowMatrixHS (X i))) = ⊤)
    (hXsa : ∀ i : Option A, (X i)† = X i)
    (T : I→ℓ²(ν→κ) →L[ℂ] ℓ²(ν→κ))
    (hT : ∀ i ∈ t, ∀ x y,
      ⟪e x,T i (e y)⟫_ℂ = ∏ v, ⟪e (x v),X (S i v) (e (y v))⟫_ℂ)
    (hblocks : ∀ i ∈ t, ∀ j : L, OneInBlock (fiber block j) (S i)) :
    ‖polynomial t a S‖ ≤ 2 ^ Fintype.card L * ‖∑ i ∈ t, a i • T i‖ ∧
    ∀ ε : ν→Bool, ‖∑ v, signValue ε v • projection t a S v‖ ≤
      Fintype.card L * ‖polynomial t a S‖ := by
  let B := QuditLocalHS.matrixBasisIso X horth hsp
  have hB (i : Option A) : B (e i) = QuditGlobalMatrixNorm.rowMatrixHS (X i) :=
    QuditLocalHS.matrixBasisIso_e X horth hsp i
  let W := B.symm
  have hW (i : Option A) : W (QuditGlobalMatrixNorm.rowMatrixHS (X i)) = e i := by
    rw [← hB i]
    exact B.symm_apply_apply _
  have hSite (s : Option A) : siteMatrix (fun b => X (some b)) s = X s := by
    cases s with
    | none => exact hX0.symm
    | some b => rfl
  have hW0 : W (QuditGlobalMatrixNorm.rowMatrixHS (1 : ℓ²(κ) →L[ℂ] ℓ²(κ))) = e none := by
    rw [← hX0]
    exact hW none
  apply lemma61 t a S block W (fun b => X (some b)) hW0
    (fun b => hW (some b)) (fun b => hXsa (some b)) T
  · intro i hi x y
    simpa only [hSite] using hT i hi x y
  · exact hblocks

/-- Physical elementary tensors exist on the finite product Hilbert space
    with exactly the matrix entries used in the comparison theorem. -/
theorem elementary_tensor_exists (X : Option A → ℓ²(κ) →L[ℂ] ℓ²(κ)) (s : ν→Option A) :
    ∃ T : ℓ²(ν→κ) →L[ℂ] ℓ²(ν→κ),
      ∀ x y, ⟪e x,T (e y)⟫_ℂ = ∏ v, ⟪e (x v),X (s v) (e (y v))⟫_ℂ :=
  QuditTensorPi.tensorPi_exists κ ν (fun v => X (s v))

theorem lemma61_card (t : Finset I) (a : I → ℂ) (S : I→ν→Option A)
    (block : ν→L) (X : Option A → ℓ²(κ) →L[ℂ] ℓ²(κ))
    (hX0 : X none = 1)
    (horth : ∀ i j, QuditLocalHS.normalizedTrace ((X i)† ∘L X j) = if i=j then 1 else 0)
    (hcard : Fintype.card (Option A) = Fintype.card κ * Fintype.card κ)
    (hXsa : ∀ i : Option A, (X i)† = X i)
    (T : I→ℓ²(ν→κ) →L[ℂ] ℓ²(ν→κ))
    (hT : ∀ i ∈ t, ∀ x y,
      ⟪e x,T i (e y)⟫_ℂ = ∏ v, ⟪e (x v),X (S i v) (e (y v))⟫_ℂ)
    (hblocks : ∀ i ∈ t, ∀ j : L, OneInBlock (fiber block j) (S i)) :
    ‖polynomial t a S‖ ≤ 2 ^ Fintype.card L * ‖∑ i ∈ t, a i • T i‖ ∧
    ∀ ε : ν→Bool, ‖∑ v, signValue ε v • projection t a S v‖ ≤
      Fintype.card L * ‖polynomial t a S‖ :=
  lemma61_trace_basis t a S block X hX0 horth
    (QuditLocalHS.rowMatrixHS_span_of_card X horth hcard) hXsa T hT hblocks

end
end QuditLemma61.TraceBasis
#print axioms QuditLemma61.TraceBasis.lemma61_trace_basis
#print axioms QuditLemma61.TraceBasis.elementary_tensor_exists

#print axioms QuditLemma61.TraceBasis.lemma61_card
