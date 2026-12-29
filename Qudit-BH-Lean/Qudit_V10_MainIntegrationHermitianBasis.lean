/- Hermitian normalized Hilbert–Schmidt orthonormal bases containing identity. -/
import Qudit_V10_MainIntegrationHermitianBase
open scoped BigOperators InnerProductSpace InnerProduct
open Classical QuditMatrixLeft QuditLocalHS QuditLemma31.HS QuditLemma61
open QuditAmplification
namespace QuditMainIntegration
noncomputable section
attribute [local instance 10000] decEqUniform
set_option maxHeartbeats 600000
set_option linter.unusedSectionVars false
variable {κ : Type*} [Fintype κ] [Nonempty κ]
local instance (κ : Type*) : InnerProductSpace ℝ (HVec κ) := InnerProductSpace.rclikeToReal ℂ _

theorem adjoint_one' : (1 : Op κ)† = 1 := by
  apply ContinuousLinearMap.ext
  intro x
  apply ext_inner_left ℂ
  intro y
  rw [ContinuousLinearMap.adjoint_inner_right]
  rfl

def hermId : hermVec κ := ⟨matrixHS (1 : Op κ), by
  change adjVec (matrixHS (1 : Op κ)) = _
  rw [adjVec_matrixHS,adjoint_one']⟩

theorem hermId_norm : ‖(hermId : hermVec κ)‖ = 1 := by
  change ‖matrixHS (1 : Op κ)‖ = 1
  have h := hsInner_one (κ:=κ)
  rw [hsInner_self] at h
  have h' : ‖matrixHS (1 : Op κ)‖^2 = 1 := by
    apply Complex.ofReal_injective
    simpa only [Complex.ofReal_one] using h
  nlinarith [norm_nonneg (matrixHS (1 : Op κ))]

theorem hermVec_decompose (z : HVec κ) :
    ∃ x y : hermVec κ, z = x.val + Complex.I • y.val := by
  let x : HVec κ := (1/2:ℂ) • (z + adjVec z)
  let y : HVec κ := (-Complex.I/2:ℂ) • (z - adjVec z)
  have hx : adjVec x = x := by
    unfold x
    rw [adjVec_smul,adjVec_add,adjVec_involution,add_comm (adjVec z) z]
    congr 1
    apply Complex.ext <;> norm_num [Complex.div_re,Complex.div_im]
  have hy : adjVec y = y := by
    unfold y
    rw [adjVec_smul,adjVec_sub,adjVec_involution,← neg_sub z (adjVec z),smul_neg,← neg_smul]
    congr 1
    apply Complex.ext <;> norm_num [Complex.div_re,Complex.div_im]
  refine ⟨⟨x,hx⟩,⟨y,hy⟩,?_⟩
  change z = x + Complex.I • y
  unfold x y
  rw [smul_smul]
  have hI : Complex.I * (-Complex.I / 2) = (1/2:ℂ) := by
    apply Complex.ext <;> norm_num [Complex.mul_re,Complex.mul_im,Complex.div_re,Complex.div_im]
  rw [hI,← smul_add]
  module

theorem hermVec_orthonormal_complex {ι : Type*} (v : ι→hermVec κ)
    (hv : Orthonormal ℝ v) : Orthonormal ℂ (fun i => (v i).val) := by
  rw [orthonormal_iff_ite] at hv ⊢
  intro i j
  have hh := hermVec_inner_real (v i) (v j)
  have hr : (⟪(v i).val,(v j).val⟫_ℂ).re = ⟪v i,v j⟫_ℝ := rfl
  rw [← hh,hr,hv]
  split <;> simp

theorem hermVec_basis_span {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ (hermVec κ)) :
    ⊤ ≤ Submodule.span ℂ (Set.range (fun i => (b i).val)) := by
  intro z _
  obtain ⟨x,y,h⟩ := hermVec_decompose z
  have hx (w : hermVec κ) :
      w.val ∈ Submodule.span ℂ (Set.range (fun i => (b i).val)) := by
    have hw := b.sum_repr w
    have hw' := congrArg (hermVec κ).subtype hw
    rw [map_sum] at hw'
    simp_rw [map_smul] at hw'
    change (∑ i, ((b.repr w i : ℝ) : ℂ) • (b i).val) = w.val at hw'
    rw [← hw']
    apply Submodule.sum_mem
    intro i _
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i,rfl⟩)
  rw [h]
  exact Submodule.add_mem _ (hx x) (Submodule.smul_mem _ _ (hx y))

theorem hermitian_local_basis_exists (A : Type*) [Fintype A]
    (hc : Fintype.card (Option A) = Fintype.card κ * Fintype.card κ) :
    ∃ X : Option A → Op κ, X none = 1 ∧
      (∀ i j, QuditLocalHS.normalizedTrace ((X i)† ∘L X j) =
        if i=j then 1 else 0) ∧ ∀ i, (X i)† = X i := by
  letI : FiniteDimensional ℂ (HVec κ) := FiniteDimensional.of_surjective
    (finiteLpEquiv (κ×κ)).symm.toLinearMap (finiteLpEquiv (κ×κ)).symm.surjective
  letI : FiniteDimensional ℝ (HVec κ) := FiniteDimensional.trans ℝ ℂ _
  let v : Set (hermVec κ) := {hermId}
  have hv : Orthonormal ℝ ((↑) : v → hermVec κ) := by
    rw [orthonormal_iff_ite]
    intro i j
    have hi : i.val = hermId := i.property
    have hj : j.val = hermId := j.property
    have hij : i=j := Subtype.ext (hi.trans hj.symm)
    rw [if_pos hij]
    change ⟪i.val,j.val⟫_ℝ = 1
    rw [hi,hj,real_inner_self_eq_norm_sq,hermId_norm]
    norm_num
  obtain ⟨u,B,hu,hB⟩ := hv.exists_orthonormalBasis_extension
  let idix : u := ⟨hermId,hu (show hermId ∈ v from rfl)⟩
  have hBc := hermVec_orthonormal_complex (fun i => B i) B.orthonormal
  let Bc := OrthonormalBasis.mk hBc (hermVec_basis_span B)
  have hcard := Module.finrank_eq_card_basis Bc.toBasis
  rw [finrank_lp,Fintype.card_prod] at hcard
  let e₀ : Option A ≃ u := Fintype.equivOfCardEq (hc.trans hcard)
  let e : Option A ≃ u := e₀.trans (Equiv.swap (e₀ none) idix)
  have he : e none = idix := Equiv.swap_apply_left _ _
  let X : Option A → Op κ := fun i => vecToOp (B (e i)).val
  refine ⟨X,?_,?_,fun i => vecToOp_selfAdjoint _⟩
  · apply matrixHS_injective
    rw [show X none = vecToOp (B (e none)).val from rfl,matrixHS_vecToOp,he]
    rw [congrFun hB idix]
    rfl
  · intro i j
    rw [← matrixHS_inner]
    simp only [X,matrixHS_vecToOp]
    have hh := (orthonormal_iff_ite.mp hBc) (e i) (e j)
    simpa only [Equiv.apply_eq_iff_eq] using hh

end
end QuditMainIntegration
#print axioms QuditMainIntegration.hermVec_decompose
#print axioms QuditMainIntegration.hermVec_basis_span
#print axioms QuditMainIntegration.hermitian_local_basis_exists
