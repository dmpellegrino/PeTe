/- Support energies and support components do not depend on the choice of
   orthonormal basis containing the identity.  This is proved for general
   finite tensor expansions with traceless local factors. -/
import Qudit_V10_ResidualIntegrationSeminorm
import Qudit_V10_MainIntegrationReduction
open scoped BigOperators InnerProductSpace
open Classical QuditMatrixLeft QuditLemma31.HS QuditExponentSelection
open QuditResidualIntegration
namespace QuditMainIntegration
noncomputable section
attribute [local instance 10000] QuditMainIntegration.decEqUniform
set_option maxHeartbeats 500000
set_option linter.unusedSectionVars false
variable {ν κ A J : Type*} [Fintype ν] [Fintype κ] [Nonempty κ] [Fintype A] [Fintype J]

theorem coeff_tensorOp_offSupport (Y : ν→Option A→Op κ) (hY : BasisValid Y)
    (T : ν→Op κ) (R : Finset ν)
    (hzero : ∀ v ∈ R, QuditLocalHS.normalizedTrace (T v) = 0)
    (hone : ∀ v ∉ R, T v = 1) (w : ν→Option A)
    (h : wordSupport w ≠ R) : coeff Y (tensorOp T) w = 0 := by
  rw [coeff,hsInner_factorized _ _ _ _ (tensorWord_coord Y w) (tensorOp_coord T)]
  have hv : ∃ v, (v ∈ wordSupport w ∧ v ∉ R) ∨ (v ∈ R ∧ v ∉ wordSupport w) := by
    by_contra hh
    push_neg at hh
    apply h
    ext v
    constructor
    · intro hv
      by_contra hR
      exact hR ((hh v).1 hv)
    · intro hv
      by_contra hR
      exact hR ((hh v).2 hv)
  obtain ⟨v,hv|hv⟩ := hv
  · apply Finset.prod_eq_zero (Finset.mem_univ v)
    rw [hone v hv.2,hsInner_one_right]
    have hw := (mem_wordSupport w v).mp hv.1
    cases he : w v with
    | none => simp [he] at hw
    | some a => rw [local_traceless Y hY v a]; simp
  · apply Finset.prod_eq_zero (Finset.mem_univ v)
    have hw : w v = none := by
      cases he : w v with
      | none => rfl
      | some a => exfalso; exact hv.2 ((mem_wordSupport w v).mpr (by simp [he]))
    rw [hw,hY.1,hsInner_one_left,hzero v hv.1]

theorem coeff_poly_sum (Y : ν→Option A→Op κ) (T : J→ν→Op κ)
    (a : J→ℂ) (w : ν→Option A) :
    coeff Y (polynomial T a) w = ∑ i, a i * coeff Y (tensorOp (T i)) w := by
  unfold coeff hsInner polynomial
  rw [matrixHS_sum]
  simp_rw [QuditMainIntegration.matrixHS_smul,inner_sum,inner_smul_right]

/-- The portion of a tensor expansion with precisely the indicated support. -/
def termPart (T : J→ν→Op κ) (a : J→ℂ) (S : J→Finset ν) (R : Finset ν) :
    Op (ν→κ) := polynomial T (fun i => if S i=R then a i else 0)

theorem termPart_coeff_zero (Y : ν→Option A→Op κ) (hY : BasisValid Y)
    (T : J→ν→Op κ) (a : J→ℂ) (S : J→Finset ν) (R : Finset ν)
    (hzero : ∀ i v, v ∈ S i → QuditLocalHS.normalizedTrace (T i v) = 0)
    (hone : ∀ i v, v ∉ S i → T i v = 1) (w : ν→Option A)
    (h : wordSupport w ≠ R) : coeff Y (termPart T a S R) w = 0 := by
  rw [termPart,coeff_poly_sum]
  apply Finset.sum_eq_zero
  intro i _
  by_cases hi : S i=R
  · rw [if_pos hi,coeff_tensorOp_offSupport Y hY (T i) (S i)
      (hzero i) (hone i) w (by rwa [hi]),mul_zero]
  · rw [if_neg hi,zero_mul]

theorem groupPart_single_support (Y : ν→Option A→Op κ) (hY : BasisValid Y)
    (hc : Fintype.card (Option A) = Fintype.card κ * Fintype.card κ)
    {d : ℕ} (R : Supports ν d) (T : Op (ν→κ))
    (hT : ∀ w : ν→Option A, wordSupport w ≠ R.val → coeff Y T w = 0) :
    groupPart Y (fun S : Supports ν d => fun t => coeff Y T (groupWord S t)) R = T := by
  have hd : ExactDegree Y T d := by
    intro w hw
    apply hT
    intro he
    exact hw (he ▸ R.property)
  have hh := exactDegree_groupOperator Y hY hc T hd
  unfold groupOperator at hh
  rw [Finset.sum_eq_single R] at hh
  · exact hh
  · intro S _ hS
    unfold groupPart
    apply Finset.sum_eq_zero
    intro t _
    change coeff Y T (groupWord S t) • tensorWord Y (groupWord S t) = 0
    rw [hT,zero_smul]
    rw [support_groupWord]
    intro he
    exact hS (Subtype.ext he)
  · simp

/-- Recover a grouped representation from any finite supported elementary
    tensor expansion, preserving each support component exactly. -/
theorem grouped_from_supported_terms (Y : ν→Option A→Op κ) (hY : BasisValid Y)
    (hc : Fintype.card (Option A) = Fintype.card κ * Fintype.card κ)
    {d : ℕ} (T : J→ν→Op κ) (a : J→ℂ) (S : J→Finset ν)
    (hS : ∀ i, (S i).card=d)
    (hzero : ∀ i v, v ∈ S i → QuditLocalHS.normalizedTrace (T i v) = 0)
    (hone : ∀ i v, v ∉ S i → T i v = 1) :
    ∃ b : Supports ν d→(Fin d→A)→ℂ,
      groupOperator Y b = polynomial T a ∧
      ∀ R, groupPart Y b R = termPart T a S R.val := by
  let b : Supports ν d→(Fin d→A)→ℂ :=
    fun R t => coeff Y (termPart T a S R.val) (groupWord R t)
  have hp (R : Supports ν d) : groupPart Y b R = termPart T a S R.val :=
    groupPart_single_support Y hY hc R (termPart T a S R.val)
      (fun w => termPart_coeff_zero Y hY T a S R.val hzero hone w)
  refine ⟨b,?_,hp⟩
  unfold groupOperator
  simp_rw [hp,termPart,polynomial]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  let R : Supports ν d := ⟨S i,hS i⟩
  rw [Finset.sum_eq_single R]
  · rw [if_pos (show S i = R.val from rfl)]
  · intro R' _ hR'
    have hne : S i ≠ R'.val := fun h => hR' (Subtype.ext h.symm)
    rw [if_neg hne,zero_smul]
  · exact fun h => (h (Finset.mem_univ R)).elim

end
end QuditMainIntegration
#print axioms QuditMainIntegration.coeff_tensorOp_offSupport
#print axioms QuditMainIntegration.groupPart_single_support
#print axioms QuditMainIntegration.grouped_from_supported_terms
