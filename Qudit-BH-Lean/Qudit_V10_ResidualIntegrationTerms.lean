/- Actual retained grouped words as the elementary tensor terms used in
   the finite sign iteration. -/
import Qudit_V10_ResidualIntegrationSurvive
import Qudit_V10_MainIntegrationReduction
open scoped BigOperators InnerProductSpace
open Finset
namespace QuditResidualIntegration
open Classical QuditAmplification QuditLemma61 QuditMatrixLeft
open QuditBlockReduction QuditExponentSelection QuditMainIntegration
noncomputable section
attribute [local instance 10000] QuditResidualIntegration.decEqUniform
set_option maxHeartbeats 400000
set_option linter.unusedSectionVars false
variable {V κ A : Type*} [Fintype V] [Fintype κ] [Nonempty κ] [Fintype A] {d : ℕ}

abbrev RetainedTerms (blk : V→Fin d) (A : Type*) :=
  {p : Supports V d × (Fin d→A) // retained p.1.val blk}

def termWord {blk : V→Fin d} (i : RetainedTerms blk A) : V→Option A :=
  groupWord i.val.1 i.val.2

def termFactors {blk : V→Fin d} (X : V→Option A→Op κ) (i : RetainedTerms blk A) (v : V) : Op κ :=
  X v (termWord i v)

def termCoeff {blk : V→Fin d} (b : Supports V d→(Fin d→A)→ℂ) (i : RetainedTerms blk A) : ℂ :=
  b i.val.1 i.val.2

def termSite (blk : V→Fin d) (M : Finset (Fin d)) (fallback : Fin d)
    (k : ℕ) (i : RetainedTerms blk A) : ↥(scheduledBlock blk M fallback k) :=
  scheduledSite blk M fallback i.val.1 i.property k

theorem termSite_other (blk : V→Fin d) (M : Finset (Fin d)) (fallback : Fin d)
    (X : V→Option A→Op κ) (hX : BasisValid X) (k : ℕ) (i : RetainedTerms blk A)
    (v : ↥(scheduledBlock blk M fallback k)) (hv : v ≠ termSite blk M fallback k i) :
    termFactors X i v.val = 1 := by
  have hn := scheduledSite_other blk M fallback i.val.1 i.property k v hv
  simp [termFactors,termWord,groupWord,hn,hX.1]

theorem termSite_trace (blk : V→Fin d) (M : Finset (Fin d)) (fallback : Fin d)
    (X : V→Option A→Op κ) (hX : BasisValid X) (k : ℕ) (i : RetainedTerms blk A) :
    QuditLocalHS.normalizedTrace (termFactors X i (termSite blk M fallback k i).val) = 0 := by
  have hm := scheduledSite_mem blk M fallback i.val.1 i.property k
  simp only [termFactors,termWord,groupWord,termSite,dif_pos hm]
  exact local_traceless X hX _ _

theorem tensorOp_word {blk : V→Fin d} (X : V→Option A→Op κ) (i : RetainedTerms blk A) :
    tensorOp (termFactors X i) = tensorWord X (termWord i) := by
  apply clm_ext_e
  intro y
  ext x
  rw [tensorOp_coord,tensorWord_coord]
  rfl

theorem retained_poly (blk : V→Fin d) (X : V→Option A→Op κ)
    (b : Supports V d→(Fin d→A)→ℂ) (hb : Transversal blk b) :
    polynomial (termFactors (blk:=blk) X) (termCoeff b) = groupOperator X b := by
  unfold polynomial
  simp_rw [tensorOp_word]
  rw [← groupOperator_pair_sum]
  rw [← Fintype.sum_subtype_add_sum_subtype (fun p : Supports V d × (Fin d→A) => retained p.1.val blk)]
  have hz : (∑ i : {p : Supports V d × (Fin d→A) // ¬ retained p.1.val blk},
      b i.val.1 i.val.2 • tensorWord X (groupWord i.val.1 i.val.2)) = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    rw [hb i.val.1 i.property,zero_smul]
  rw [hz,add_zero]
  rfl

def termSurvivingWord (blk : V→Fin d) (M : Finset (Fin d)) (fallback : Fin d)
    (i : RetainedTerms blk A) : Survive blk M fallback → Option A :=
  fun v => termWord i v.val

def termSurvivingSupport (blk : V→Fin d) (M : Finset (Fin d)) (fallback : Fin d)
    (i : RetainedTerms blk A) : Supports (Survive blk M fallback) (d-M.card) :=
  survivingSupport blk M fallback i.val.1 i.property

theorem termSurvivingWord_support (blk : V→Fin d) (M : Finset (Fin d)) (fallback : Fin d)
    (i : RetainedTerms blk A) :
    wordSupport (termSurvivingWord blk M fallback i) = (termSurvivingSupport blk M fallback i).val := by
  ext v
  change (v ∈ wordSupport (termSurvivingWord blk M fallback i)) ↔ v ∈ restrictSet _ i.val.1.val
  simp [wordSupport,termSurvivingWord,termWord,groupWord,restrictSet]

theorem termSurvivingWord_one (blk : V→Fin d) (M : Finset (Fin d)) (fallback : Fin d)
    (i : RetainedTerms blk A) (c : Fin (d-M.card)) :
    ∃ v : Survive blk M fallback,
      v ∈ wordSupport (termSurvivingWord blk M fallback i) ∧ remainingColor blk M fallback v = c ∧
      ∀ u : Survive blk M fallback, u ∈ wordSupport (termSurvivingWord blk M fallback i) →
        remainingColor blk M fallback u = c → u = v := by
  rw [termSurvivingWord_support]
  simpa [termSurvivingSupport,survivingSupport,restrictSet] using
    survive_one blk M fallback i.val.1 i.property c

theorem surviving_mask_poly (blk : V→Fin d) (M : Finset (Fin d)) (fallback : Fin d)
    (X : V→Option A→Op κ) (b : Supports V d→(Fin d→A)→ℂ) (hb : Transversal blk b)
    (R : Supports (Survive blk M fallback) (d-M.card))
    (hR : missingBlocks blk (liftSupport R).val = M) :
    polynomial (termFactors (blk:=blk) X)
      (maskCoeff (termSurvivingSupport blk M fallback) R (termCoeff b)) =
        initialFibre X b (liftSupport R).val := by
  rw [initialFibre_eq]
  let b' : Supports V d→(Fin d→A)→ℂ := fun S t => if (liftSupport R).val ⊆ S.val then b S t else 0
  have hb' : Transversal blk b' := by
    intro S hS t
    simp [b',hb S hS t]
  rw [← retained_poly blk X b' hb']
  congr 1
  funext i
  simp only [maskCoeff,termCoeff,termSurvivingSupport]
  simp only [surviving_eq_iff_subset blk M fallback i.val.1 i.property R hR,b']

end
end QuditResidualIntegration
#print axioms QuditResidualIntegration.retained_poly
#print axioms QuditResidualIntegration.termSurvivingWord_one
#print axioms QuditResidualIntegration.surviving_mask_poly
