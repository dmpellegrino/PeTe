import BHProgressions.Concentration
import BHProgressions.Deletion
import BHProgressions.DeletionChain

/-! Assembly of the finite concentration lemma. The analytic inputs are the
Parseval estimate, exposed-pair estimate and two elementary norm bounds.
The deletion sequence and all scalar recurrence steps are constructed here,
rather than assumed. -/

open scoped BigOperators

namespace BHProgressions.ConcentrationAssembly
open DeletionChain
variable {G : Type*} [DecidableEq G]

omit [DecidableEq G] in
theorem energy_mono (c : G → ℂ) {T S : Finset G} (h : T ⊆ S) :
    Deletion.energy T c ≤ Deletion.energy S c := by
  unfold Deletion.energy
  exact Finset.sum_le_sum_of_subset_of_nonneg h (fun _ _ _ => sq_nonneg _)

/-- The entire concentration estimate on a finite support, conditional only on
the stated norm estimates for its sub-supports. In particular, the sequence
of erasures and removed masses is not an extra hypothesis. -/
theorem concentration_of_norm_estimates
    (S : Finset G) (c : G → ℂ) (q : Finset G → ℝ) (delta : ℝ)
    (hN : 2 ≤ S.card) (hE : Deletion.energy S c = 1)
    (hQ0 : ∀ T : Finset G, 0 ≤ q T)
    (hQ1 : ∀ T ⊆ S, q T ≤ ∑ j ∈ T, ‖c j‖)
    (hP : ∀ T ⊆ S, Deletion.energy T c ≤ (q T)^2)
    (hT : ∀ T ⊆ S, ∀ x ∈ T, q (T.erase x) ≤ q T + ‖c x‖)
    (hX : ∀ T ⊆ S, 2 ≤ T.card →
      ∃ x ∈ T, ∃ y ∈ T, x ≠ y ∧
        ‖c x‖*‖c y‖ ≤ Deletion.deficit T c q)
    (hDelta0 : 0 ≤ delta) (hDelta1 : delta ≤ 1)
    (hInit : Deletion.deficit S c q ≤ delta)
    (a : G) (haMax : ∀ x ∈ S, ‖c x‖ ≤ ‖c a‖) :
    1 - ‖c a‖^2 ≤ 25 * (S.card : ℝ) * ((S.card - 1 : ℕ) : ℝ) *
      Real.rpow delta ((1/2 : ℝ)^(S.card - 2)) := by
  let good : Finset G → G → Prop := fun T x =>
    ‖c x‖^2 ≤ Deletion.deficit T c q ∧
      Deletion.deficit (T.erase x) c q ≤
        Deletion.deficit T c q + 2*q T*‖c x‖ + 2*‖c x‖^2
  have H : DeletionCondition S good := by
    intro T hsub hcard
    obtain ⟨x, hx, _, hsmall, hdef⟩ := Deletion.exists_erasure_deficit T c q
      hQ0 (hT T hsub) (hX T hsub hcard)
    exact ⟨x, hx, hsmall, hdef⟩
  let T := eraseChain S good H
  let d : ℕ → ℝ := fun k => Deletion.deficit (T k) c q
  let r := removedMass S good H (fun x => ‖c x‖^2)
  have hsub (k : ℕ) : T k ⊆ S := eraseChain_subset S good H k
  have hB (k : ℕ) : q (T k) ≤ Real.sqrt (S.card : ℝ) := by
    have hcard : ((T k).card : ℝ) ≤ (S.card : ℝ) := by
      exact_mod_cast Finset.card_le_card (hsub k)
    have hET : Deletion.energy (T k) c ≤ 1 := by
      simpa only [hE] using energy_mono c (hsub k)
    exact Deletion.norm_le_sqrt_card_bound (T k) c (q (T k)) (S.card : ℝ)
      (hQ0 _) (hQ1 _ (hsub k)) hET hcard
  have hn (k : ℕ) : 0 ≤ d k := by
    change 0 ≤ (q (T k))^2 - Deletion.energy (T k) c
    linarith [hP (T k) (hsub k)]
  have hdN (k : ℕ) : d k ≤ (S.card : ℝ) := by
    have hprod := mul_nonneg (sub_nonneg.mpr (hB k))
      (add_nonneg (Real.sqrt_nonneg (S.card : ℝ)) (hQ0 (T k)))
    have hs := Real.sq_sqrt (show 0 ≤ (S.card : ℝ) by positivity)
    change (q (T k))^2 - Deletion.energy (T k) c ≤ (S.card : ℝ)
    nlinarith [Deletion.energy_nonneg (T k) c]
  have hStep (k : ℕ) : d (k+1) ≤ 5 * Real.sqrt (S.card : ℝ) * Real.sqrt (d k) := by
    by_cases hcard : 2 ≤ (T k).card
    · obtain ⟨x, hx, hgood, he⟩ := eraseStep_spec S good H (T k) (hsub k) hcard
      have hnxt : T (k+1) = (T k).erase x := he
      have hsmall : ‖c x‖^2 ≤ d k := hgood.1
      have hdel : d (k+1) ≤ d k + 2*q (T k)*‖c x‖ + 2*‖c x‖^2 := by
        change Deletion.deficit (T (k+1)) c q ≤ _
        rw [hnxt]
        exact hgood.2
      apply Concentration.deletion_deficit (S.card : ℝ) (d k) (d (k+1))
        (q (T k)) ‖c x‖ (hn k) (hdN k) (hQ0 _) (hB k) hsmall
      simpa only [abs_of_nonneg (norm_nonneg (c x))] using hdel
    · have hnxt : T (k+1) = T k := by
        change eraseStep S good H (T k) = T k
        classical
        unfold eraseStep
        rw [dif_neg (fun h => hcard h.2)]
      have heq : d (k+1) = d k := congrArg (fun U => Deletion.deficit U c q) hnxt
      rw [heq]
      have hz : (0:ℝ)^2 ≤ d k := by simpa using hn k
      apply Concentration.deletion_deficit (S.card : ℝ) (d k) (d k) 0 0
        (hn k) (hdN k) le_rfl (Real.sqrt_nonneg _) hz
      simp
  have hRemoved : ∀ k ∈ Finset.range (S.card - 1), r k ≤ d k := by
    intro k hk
    obtain ⟨x, hx, hgood, _, hr⟩ := removedMass_spec S good H
      (fun x => ‖c x‖^2) k (Finset.mem_range.mp hk)
    change removedMass S good H (fun x => ‖c x‖^2) k ≤ d k
    rw [hr]
    exact hgood.1
  have hS : S.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨x, hx, _, hterm⟩ := terminal_energy S good H (fun x => ‖c x‖^2) hS
  have hterm' : (∑ k ∈ Finset.range (S.card - 1), r k) + ‖c x‖^2 = 1 := by
    change _ = Deletion.energy S c at hterm
    simpa only [hE] using hterm
  have hxsq : ‖c x‖^2 ≤ ‖c a‖^2 := by
    have hp := mul_nonneg (sub_nonneg.mpr (haMax x hx))
      (add_nonneg (norm_nonneg (c a)) (norm_nonneg (c x)))
    nlinarith
  have hfinal : 1 - (∑ k ∈ Finset.range (S.card - 1), r k) ≤ ‖c a‖^2 := by linarith
  exact Concentration.concentration_mass_rpow S.card delta d r hN hDelta0 hDelta1
    hInit hStep hRemoved (‖c a‖^2) hfinal

end BHProgressions.ConcentrationAssembly

#print axioms BHProgressions.ConcentrationAssembly.energy_mono
#print axioms BHProgressions.ConcentrationAssembly.concentration_of_norm_estimates
