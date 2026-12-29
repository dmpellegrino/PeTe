/- Section 3 integration: apply the weighted theorem on exactly surviving
   sites of a missing-block class and combine certified sign iteration. -/
import Qudit_V10_ResidualIntegrationTerms
import Qudit_V10_ResidualIntegrationClassSum
import Qudit_V10_ResidualIntegrationWeightedInterface

open scoped BigOperators
open Finset
namespace QuditResidualIntegration
open Classical QuditBlockReduction QuditExponentSelection QuditMainIntegration
open QuditExponentDeduction QuditMatrixLeft
noncomputable section
attribute [local instance 10000] QuditResidualIntegration.decEqUniform
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 200000
set_option linter.unusedSectionVars false

section Retained
variable {V A : Type} [Fintype V] [Fintype A] {d K : ℕ} [Nonempty (Fin K)]

theorem retainedClass_bound (C : ℝ) (hC : 1 ≤ C) (hW : WeightedTermsEstimate K C)
    (blk : V→Fin d) (M : Finset (Fin d)) (fallback : Fin d) (hM : M.card < d)
    (X : V→Option A→Op (Fin K)) (hX : BasisValid X)
    (b : Supports V d→(Fin d→A)→ℂ) (hb : Transversal blk b)
    (w : Supports V (d-M.card)→ℝ) (hw : QuditWeights.Admissible (fun R : Supports V (d-M.card) => R.val) w) :
    (∑ R, if missingBlocks blk R.val = M then w R * ‖matrixHS (initialFibre X b R.val)‖ else 0) ≤
      (3:ℝ)^M.card * C^(d-M.card) * (4*Real.sqrt (K:ℝ))^M.card * ‖groupOperator X b‖ := by
  let E := scheduledBlock blk M fallback
  let Y := termFactors (blk:=blk) X
  let a : RetainedTerms blk A → ℂ := termCoeff b
  let v := termSite (A:=A) blk M fallback
  let g := termSurvivingSupport (A:=A) blk M fallback
  let w' := fun R : Supports (Survive blk M fallback) (d-M.card) => w (liftSupport R)
  have hw' : QuditWeights.Admissible (fun R : Supports (Survive blk M fallback) (d-M.card) => R.val) w' :=
    liftedWeight_admissible w hw
  have hclass := classSum_le_surviving blk M fallback
    (fun R => w R * ‖matrixHS (initialFibre X b R.val)‖)
    (fun R => w' R * ‖matrixHS (polynomial Y (maskCoeff g R a))‖)
    (fun R => mul_nonneg (hw.1 R) (norm_nonneg _))
    (fun R => mul_nonneg (hw'.1 R) (norm_nonneg _))
    (fun R hR => by
      have he := surviving_mask_poly blk M fallback X b hb R hR
      change _ = w (liftSupport R) * ‖matrixHS (polynomial (termFactors (blk:=blk) X)
        (maskCoeff (termSurvivingSupport blk M fallback) R (termCoeff b)))‖
      rw [he])
  have hdis (k : ℕ) (hk : k < M.card) (l : ℕ) (hl : l < k) : Disjoint (E l) (E k) :=
    scheduledBlock_disjoint blk M fallback hl hk
  have hother (k : ℕ) (hk : k < M.card) (i : RetainedTerms blk A)
      (u : ↥(E k)) (hu : u ≠ v k i) : Y i u.val = 1 :=
    termSite_other blk M fallback X hX k i u hu
  have htrace (k : ℕ) (hk : k < M.card) (i : RetainedTerms blk A) :
      QuditLocalHS.normalizedTrace (Y i (v k i).val) = 0 :=
    termSite_trace blk M fallback X hX k i
  have hret (i : RetainedTerms blk A) : retained (g i).val (remainingColor blk M fallback) := by
    intro u z he
    apply Subtype.ext
    apply Subtype.ext
    have hu : u.val.val ∈ i.val.1.val := (Finset.mem_filter.mp u.property).2
    have hz : z.val.val ∈ i.val.1.val := (Finset.mem_filter.mp z.property).2
    exact congrArg (fun t : ↥i.val.1.val => t.val) (i.property
      (a₁:=⟨u.val.val,hu⟩) (a₂:=⟨z.val.val,hz⟩)
      ((remainingColor_eq_iff blk M fallback u.val z.val).mp he))
  have hzero (i : RetainedTerms blk A) (u : Survive blk M fallback) (hu : u ∈ (g i).val) :
      QuditLocalHS.normalizedTrace (Y i u.val) = 0 := by
    have hm : u.val ∈ i.val.1.val := (Finset.mem_filter.mp hu).2
    simp only [Y,termFactors,termWord,groupWord,dif_pos hm]
    exact local_traceless X hX _ _
  have hone (i : RetainedTerms blk A) (u : Survive blk M fallback) (hu : u ∉ (g i).val) :
      Y i u.val = 1 := by
    have hm : u.val ∉ i.val.1.val := fun h => hu (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
    simp [Y,termFactors,termWord,groupWord,hm,hX.1]
  have hh := weighted_iterated_complement E Y v a M.card hdis hother htrace
    g w' hw'.1 (C^(d-M.card)) (by positivity) (fun p => by
      have hP := hW (Survive blk M fallback) (RetainedTerms blk A) (d-M.card)
        (Nat.sub_pos_of_lt hM) (remainingColor blk M fallback) g
        (fun i u => Y i u.val) (coeffAfter E Y v a M.card p) hret hzero hone w' hw'
      simpa only [complementPoly] using hP)
  have hpoly := retained_poly blk X b hb
  change polynomial Y a = groupOperator X b at hpoly
  rw [hpoly,Fintype.card_fin] at hh
  exact hclass.trans hh

end Retained

theorem missingClass_of_weightedTerms (K : ℕ) [Nonempty (Fin K)] (hK : 2 ≤ K)
    (C : ℝ) (hC : 1 ≤ C) (hW : WeightedTermsEstimate K C) :
    MissingClassEstimate K (24*C) := by
  intro n d hd hn X hX b j w blk hb hw M
  by_cases hM : M.card = j.val
  · rcases j with ⟨j,hj⟩
    change M.card = j at hM
    subst j
    have hh := retainedClass_bound C hC hW blk M ⟨M.card,hj⟩ hj X hX b hb w hw
    have hzero : 0 ≤ (3:ℝ)^M.card * C^(d-M.card) * (4*Real.sqrt (K:ℝ))^M.card *
        ‖groupOperator X b‖ := by positivity
    have htwo : (1:ℝ) ≤ 2^d := one_le_pow₀ (by norm_num)
    have ha := QuditExponentAveraging.absorb_factors d M.card hj.le C (K:ℝ)
      ‖groupOperator X b‖ hC (by exact_mod_cast (lt_of_lt_of_le (by decide : 0 < 2) hK))
      (norm_nonneg _)
    have he : (3:ℝ)^M.card * C^(d-M.card) * (4*Real.sqrt (K:ℝ))^M.card *
        ‖groupOperator X b‖ ≤ (24*C)^d * ‖groupOperator X b‖ * (K:ℝ)^((M.card:ℝ)/2) := by
      calc
        _ ≤ (2:ℝ)^d * ((3:ℝ)^M.card * C^(d-M.card) * (4*Real.sqrt (K:ℝ))^M.card *
            ‖groupOperator X b‖) := by
          simpa only [one_mul] using mul_le_mul_of_nonneg_right htwo hzero
        _ ≤ _ := ha.trans_eq (by ring)
    have hfinal := hh.trans he
    simp_rw [← initialFibre_residual X hX b ⟨M.card,hj⟩]
    simpa only [matrixHS_canonical] using hfinal
  · rw [classSum_zero_wrongCard blk M X hX b hb j w hM]
    positivity

end
end QuditResidualIntegration
#print axioms QuditResidualIntegration.retainedClass_bound
#print axioms QuditResidualIntegration.missingClass_of_weightedTerms
