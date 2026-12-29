import Qudit_B_Unitary
import Qudit_B_Expansion
import Qudit_V10_MainIntegrationHermitianBasis
open scoped BigOperators InnerProductSpace InnerProduct
open Classical QuditAmplification QuditMatrixLeft QuditLocalHS QuditLemma31.HS
namespace QuditMainIntegration
noncomputable section
set_option maxHeartbeats 800000
attribute [local instance 10000] decEqUniform
variable {K q h : ℕ} [Nonempty (Fin K)]

theorem spread (H : Fin q → Op (Fin K))
    (hs : ∀ i, (H i)† = H i) (ht : ∀ i, normalizedTrace (H i) = 0)
    (ho : ∀ i j, normalizedTrace ((H i)† ∘L H j) = if i=j then 1 else 0)
    (g : Fin q × Fin h ↪ Alphabet K) (hh : 0 < h) :
    ∃ X : Option (Alphabet K) → Op (Fin K), X none = 1 ∧
      (∀ n : ℕ, BasisValid (fun _ : Fin n => X)) ∧
      ∀ a, H a = (Real.sqrt h)⁻¹ • ∑ b, X (some (g (a,b))) := by
  letI : FiniteDimensional ℂ (HVec (Fin K)) := FiniteDimensional.of_surjective
    (finiteLpEquiv (Fin K × Fin K)).symm.toLinearMap (finiteLpEquiv (Fin K × Fin K)).symm.surjective
  let v : Option (Fin q) → HVec (Fin K) := fun i => matrixHS (i.elim 1 H)
  have hv : Orthonormal ℂ v := by
    rw [orthonormal_iff_ite]
    intro i j
    cases i <;> cases j <;> simp only [v,Option.elim_none,Option.elim_some,matrixHS_inner]
    · rw [adjoint_one',if_pos trivial, ← trace_eq]; exact QuditPartialTrace.normalizedTrace_one (I := Fin K)
    · rw [adjoint_one',if_neg (by simp)]; exact ht _
    · rw [hs,if_neg (by simp)]; exact ht _
    · simp only [ho,Option.some.injEq]
  have dim : Module.finrank ℂ (HVec (Fin K)) = Fintype.card (Option (Alphabet K)) := by
    rw [finrank_lp,Fintype.card_prod]
    simp only [Fintype.card_option,Fintype.card_fin,Alphabet]
    have hp : 0 < K := Fin.pos_iff_nonempty.mpr inferInstance
    rw [← pow_two,Nat.sub_add_cancel (by exact Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ hp.ne'))]
  obtain ⟨B,hB⟩ := QuditUnitary.rotate dim g hh hv
  let X := fun i => vecToOp (B i)
  have hx (i) : matrixHS (X i) = B i := matrixHS_vecToOp _
  have idX : X none = 1 := by
    apply matrixHS_injective
    rw [hx]
    exact (hB none).symm
  refine ⟨X,idX,fun n => ⟨fun _ => idX,?_⟩,?_⟩
  · intro _ i j
    rw [← matrixHS_inner,hx,hx]
    have ht' := orthonormal_iff_ite.mp B.orthonormal i j
    by_cases he : i=j
    · simpa only [if_pos he] using ht'
    · simpa only [if_neg he] using ht'
  · intro a
    apply matrixHS_injective
    rw [← Complex.coe_smul,QuditMainIntegration.matrixHS_smul,matrixHS_sum]
    simp_rw [hx]
    rw [Complex.ofReal_inv]
    exact hB (some a)
#print axioms spread
end
end QuditMainIntegration
