/- A class of original residual supports embeds into supports on surviving
   sites; masks and weights can be compared without any counting loss. -/
import Qudit_V10_ResidualIntegrationSurvive
import Qudit_V10_MainIntegrationReduction
open scoped BigOperators
open Finset
namespace QuditResidualIntegration
open Classical QuditBlockReduction QuditMainIntegration QuditExponentSelection QuditExponentDeduction QuditMatrixLeft
noncomputable section
attribute [local instance 10000] QuditResidualIntegration.decEqUniform
set_option linter.unusedSectionVars false
variable {V : Type*} [Fintype V] {d : ℕ}

theorem classSum_le_surviving (blk : V→Fin d) (M : Finset (Fin d)) (fallback : Fin d)
    (f : Supports V (d-M.card) → ℝ)
    (g : Supports (Survive blk M fallback) (d-M.card) → ℝ)
    (hf : ∀ R, 0 ≤ f R) (hg : ∀ R, 0 ≤ g R)
    (h : ∀ R : Supports (Survive blk M fallback) (d-M.card),
      missingBlocks blk (liftSupport R).val = M → f (liftSupport R) = g R) :
    (∑ R, if missingBlocks blk R.val = M then f R else 0) ≤ ∑ R, g R := by
  let s := Finset.univ.filter (fun R : Supports V (d-M.card) => missingBlocks blk R.val = M)
  let t := (Finset.univ : Finset (Supports (Survive blk M fallback) (d-M.card))).image liftSupport
  have hst : s ⊆ t := by
    intro R hR
    obtain ⟨Q,hQ⟩ := liftSupport_exists blk M fallback R (Finset.mem_filter.mp hR).2
    exact Finset.mem_image.mpr ⟨Q,Finset.mem_univ _,hQ⟩
  let F := fun R : Supports V (d-M.card) => if missingBlocks blk R.val = M then f R else 0
  change (∑ R, F R) ≤ _
  calc
    _ = ∑ R ∈ s, F R := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro R _
      by_cases hR : missingBlocks blk R.val = M <;> simp [F,hR]
    _ ≤ ∑ R ∈ t, F R := Finset.sum_le_sum_of_subset_of_nonneg hst (fun R _ _ => by
      by_cases hR : missingBlocks blk R.val = M <;> simp [F,hR,hf])
    _ = ∑ R, F (liftSupport R) := by
      unfold t
      rw [Finset.sum_image (fun x _ y _ he => liftSupport_injective he)]
    _ ≤ ∑ R, g R := by
      apply Finset.sum_le_sum
      intro R _
      by_cases hR : missingBlocks blk (liftSupport R).val = M
      · simp [F,hR,h R hR]
      · simp [F,hR,hg]

section Zero
variable {κ A : Type*} [Fintype κ] [Nonempty κ] [Fintype A]
theorem residual_zero_notRetained (blk : V→Fin d) (X : V→Option A→Op κ) (hX : BasisValid X)
    (b : Supports V d→(Fin d→A)→ℂ) (hb : Transversal blk b)
    (j : Fin d) (R : Supports V (d-j)) (hR : ¬ retained R.val blk) :
    residual (fun S => ‖matrixHS (groupPart X b S)‖) j R = 0 := by
  have hh := initialFibre_residual X hX b j R
  simp only [matrixHS_canonical] at hh ⊢
  rw [← hh]
  have hz : initialFibre X b R.val = 0 := by
    unfold initialFibre
    apply Finset.sum_eq_zero
    intro S _
    by_cases h : R.val ⊆ S.val
    · have hn : ¬ retained S.val blk := fun hS => hR (subset_retained blk _ _ h hS)
      simp [h,groupPart,hb S hn]
    · simp [h]
  rw [hz]
  have hzero : matrixHS (0 : Op (V→κ)) = 0 := by
    ext ⟨i,j⟩
    simp [matrixHS_apply]
  simp only [matrixHS_canonical] at hzero
  rw [hzero,norm_zero]

theorem classSum_zero_wrongCard (blk : V→Fin d) (M : Finset (Fin d))
    (X : V→Option A→Op κ) (hX : BasisValid X)
    (b : Supports V d→(Fin d→A)→ℂ) (hb : Transversal blk b)
    (j : Fin d) (w : Supports V (d-j)→ℝ) (hM : M.card ≠ j.val) :
    (∑ R, if missingBlocks blk R.val = M then w R * residual
      (fun S => ‖matrixHS (groupPart X b S)‖) j R else 0) = 0 := by
  apply Finset.sum_eq_zero
  intro R _
  by_cases hR : missingBlocks blk R.val = M
  · have hn : ¬ retained R.val blk := by
      intro hh
      have he := missingBlocks_card blk R.val hh
      rw [hR,R.property,Nat.sub_sub_self j.isLt.le] at he
      exact hM he
    rw [if_pos hR,residual_zero_notRetained blk X hX b hb j R hn,mul_zero]
  · simp [hR]
end Zero
end
end QuditResidualIntegration
#print axioms QuditResidualIntegration.classSum_le_surviving
#print axioms QuditResidualIntegration.classSum_zero_wrongCard
