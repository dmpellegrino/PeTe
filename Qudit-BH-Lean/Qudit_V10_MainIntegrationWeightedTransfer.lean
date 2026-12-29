/- Transfer the concrete Hermitian-basis estimate to arbitrary supported
   elementary tensor terms, preserving all support components. -/
import Qudit_V10_MainIntegrationSupportTransfer
import Qudit_V10_MainIntegrationHermitianBasis
import Qudit_V10_ResidualIntegrationClass
open scoped BigOperators InnerProductSpace InnerProduct
open Classical QuditMatrixLeft QuditExponentSelection QuditResidualIntegration QuditBlockReduction
namespace QuditMainIntegration
noncomputable section
attribute [local instance 10000] QuditMainIntegration.decEqUniform
set_option maxHeartbeats 500000
set_option linter.unusedSectionVars false

def GroupedHermitianEstimate (K : ℕ) (C : ℝ) : Prop :=
  ∀ (ν : Type) [Fintype ν] (r : ℕ), 0<r →
    ∀ (Y : ν→Option (Alphabet K)→Op (Fin K)), BasisValid Y →
    (∀ v i, (Y v i)† = Y v i) →
    ∀ (b : Supports ν r→(Fin r→Alphabet K)→ℂ) (blk : ν→Fin r),
      Transversal blk b →
      ∀ (w : Supports ν r→ℝ),
      QuditWeights.Admissible (fun R : Supports ν r => R.val) w →
      (∑ R, w R * ‖matrixHS (groupPart Y b R)‖) ≤
        C^r * ‖groupOperator Y b‖

theorem groupPart_zero_implies_coeff_zero {ν κ A : Type*} [Fintype ν] [Fintype κ]
    [Nonempty κ] [Fintype A] {r : ℕ} (Y : ν→Option A→Op κ)
    (hY : BasisValid Y) (b : Supports ν r→(Fin r→A)→ℂ) (R : Supports ν r)
    (hz : groupPart Y b R = 0) : ∀ t, b R t = 0 := by
  intro t
  have h0 : matrixHS (0 : Op (ν→κ)) = 0 := by
    ext ⟨i,j⟩; simp [matrixHS_apply]
  have hs := groupPart_parseval_sq Y hY b R
  rw [hz,h0,norm_zero,zero_pow (Nat.succ_ne_zero 1)] at hs
  have ht : ‖b R t‖^2 ≤ ∑ u, ‖b R u‖^2 :=
    Finset.single_le_sum (f:=fun u => ‖b R u‖^2) (fun u _ => sq_nonneg _) (Finset.mem_univ t)
  rw [← hs] at ht
  exact norm_eq_zero.mp (by nlinarith [norm_nonneg (b R t)])

theorem termPart_eq_mask {ν κ J : Type*} [Fintype ν] [Fintype κ] [Nonempty κ]
    [Fintype J] {r : ℕ} (X : J→ν→Op κ) (a : J→ℂ) (S : J→Supports ν r)
    (R : Supports ν r) :
    termPart X a (fun i => (S i).val) R.val = polynomial X (maskCoeff S R a) := by
  unfold termPart
  congr 1
  funext i
  unfold maskCoeff
  by_cases h : S i=R
  · rw [if_pos h,if_pos (congrArg Subtype.val h)]
  · rw [if_neg h,if_neg (fun he => h (Subtype.ext he))]

theorem weightedTerms_of_groupedHermitian (K : ℕ) [Nonempty (Fin K)] (hK : 2≤K)
    (C : ℝ) (h : GroupedHermitianEstimate K C) : WeightedTermsEstimate K C := by
  intro ν J _ _ r hr blk S X a hret hzero hone w hw
  have hc : Fintype.card (Option (Alphabet K)) = Fintype.card (Fin K) * Fintype.card (Fin K) := by
    simp only [Fintype.card_option,Fintype.card_fin]
    have hp : 1 ≤ K^2 := by nlinarith
    simpa only [pow_two] using Nat.sub_add_cancel hp
  obtain ⟨Y0,hY0,hYorth,hYsa⟩ := hermitian_local_basis_exists (κ:=Fin K) (Alphabet K) hc
  let Y : ν→Option (Alphabet K)→Op (Fin K) := fun _ => Y0
  have hY : BasisValid Y := ⟨fun _ => hY0,fun _ => hYorth⟩
  obtain ⟨b,hOp,hPart⟩ := grouped_from_supported_terms Y hY hc X a
    (fun i => (S i).val) (fun i => (S i).property) hzero hone
  have hPart' (R : Supports ν r) : groupPart Y b R = polynomial X (maskCoeff S R a) :=
    (hPart R).trans (termPart_eq_mask X a S R)
  have hb : Transversal blk b := by
    intro R hR
    apply groupPart_zero_implies_coeff_zero Y hY b R
    rw [hPart']
    unfold polynomial maskCoeff
    apply Finset.sum_eq_zero
    intro i _
    have hn : S i ≠ R := fun he => hR (he ▸ hret i)
    rw [if_neg hn,zero_smul]
  have hh := h ν r hr Y hY (fun _ i => hYsa i) b blk hb w hw
  rw [hOp] at hh
  simp_rw [hPart'] at hh
  exact hh

end
end QuditMainIntegration
#print axioms QuditMainIntegration.weightedTerms_of_groupedHermitian
