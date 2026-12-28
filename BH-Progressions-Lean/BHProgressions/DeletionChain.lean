import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Finset.Max
import Mathlib.Tactic

/-! Generic finite support deletion chain and telescoping mass.
The analytic small-mass property remains an explicit parameter. -/
open scoped BigOperators

namespace BHProgressions.DeletionChain
variable {I : Type*} [DecidableEq I]

def DeletionCondition (S : Finset I) (good : Finset I → I → Prop) : Prop :=
  ∀ T : Finset I, T ⊆ S → 2 ≤ T.card → ∃ x ∈ T, good T x

noncomputable def eraseStep (S : Finset I) (good : Finset I → I → Prop)
    (H : DeletionCondition S good) (T : Finset I) : Finset I := by
  classical
  exact if h : T ⊆ S ∧ 2 ≤ T.card
    then T.erase (Classical.choose (H T h.1 h.2))
    else T

theorem eraseStep_subset (S : Finset I) (good : Finset I → I → Prop)
    (H : DeletionCondition S good) (T : Finset I) :
    eraseStep S good H T ⊆ T := by
  classical
  unfold eraseStep
  split
  · exact Finset.erase_subset _ _
  · exact subset_rfl

theorem eraseStep_spec (S : Finset I) (good : Finset I → I → Prop)
    (H : DeletionCondition S good) (T : Finset I)
    (hsub : T ⊆ S) (hcard : 2 ≤ T.card) :
    ∃ x ∈ T, good T x ∧ eraseStep S good H T = T.erase x := by
  classical
  let hs := H T hsub hcard
  let x := Classical.choose hs
  have hx := Classical.choose_spec hs
  refine ⟨x, hx.1, hx.2, ?_⟩
  unfold eraseStep
  rw [dif_pos (show T ⊆ S ∧ 2 ≤ T.card from ⟨hsub, hcard⟩)]

noncomputable def eraseChain (S : Finset I) (good : Finset I → I → Prop)
    (H : DeletionCondition S good) : ℕ → Finset I
  | 0 => S
  | k + 1 => eraseStep S good H (eraseChain S good H k)

theorem eraseChain_subset (S : Finset I) (good : Finset I → I → Prop)
    (H : DeletionCondition S good) (k : ℕ) :
    eraseChain S good H k ⊆ S := by
  induction k with
  | zero => exact subset_rfl
  | succ k ih =>
    change eraseStep S good H (eraseChain S good H k) ⊆ S
    exact (eraseStep_subset S good H _).trans ih

theorem eraseChain_card (S : Finset I) (good : Finset I → I → Prop)
    (H : DeletionCondition S good) :
    ∀ k : ℕ, k ≤ S.card - 1 → (eraseChain S good H k).card = S.card - k := by
  intro k
  induction k with
  | zero =>
    intro hk
    simp [eraseChain]
  | succ k ih =>
    intro hk
    have hk' : k ≤ S.card - 1 := by omega
    have hc := ih hk'
    have h2 : 2 ≤ (eraseChain S good H k).card := by omega
    obtain ⟨x, hx, hgood, he⟩ :=
      eraseStep_spec S good H (eraseChain S good H k)
        (eraseChain_subset S good H k) h2
    change (eraseStep S good H (eraseChain S good H k)).card = S.card - (k + 1)
    rw [he, Finset.card_erase_of_mem hx, hc]
    omega

theorem eraseChain_terminal (S : Finset I) (good : Finset I → I → Prop)
    (H : DeletionCondition S good) (hS : S.Nonempty) :
    ∃ x ∈ S, eraseChain S good H (S.card - 1) = {x} := by
  have hc := eraseChain_card S good H (S.card - 1) le_rfl
  have hp : 0 < S.card := Finset.card_pos.mpr hS
  have h1 : (eraseChain S good H (S.card - 1)).card = 1 := by omega
  obtain ⟨x, hx⟩ := Finset.card_eq_one.mp h1
  have hmem : x ∈ eraseChain S good H (S.card - 1) := by rw [hx]; simp
  exact ⟨x, eraseChain_subset S good H _ hmem, hx⟩

noncomputable def removedMass (S : Finset I) (good : Finset I → I → Prop)
    (H : DeletionCondition S good) (w : I → ℝ) (k : ℕ) : ℝ :=
  (∑ x ∈ eraseChain S good H k, w x) -
    ∑ x ∈ eraseChain S good H (k + 1), w x

theorem removedMass_spec (S : Finset I) (good : Finset I → I → Prop)
    (H : DeletionCondition S good) (w : I → ℝ) (k : ℕ)
    (hk : k < S.card - 1) :
    ∃ x ∈ eraseChain S good H k, good (eraseChain S good H k) x ∧
      eraseChain S good H (k + 1) = (eraseChain S good H k).erase x ∧
      removedMass S good H w k = w x := by
  have hc := eraseChain_card S good H k hk.le
  have h2 : 2 ≤ (eraseChain S good H k).card := by omega
  obtain ⟨x, hx, hgood, he⟩ :=
    eraseStep_spec S good H (eraseChain S good H k)
      (eraseChain_subset S good H k) h2
  have he' : eraseChain S good H (k + 1) = (eraseChain S good H k).erase x := he
  refine ⟨x, hx, hgood, he', ?_⟩
  unfold removedMass
  rw [he']
  have hs := Finset.sum_erase_add (eraseChain S good H k) w hx
  linarith

theorem removedMass_telescope (S : Finset I) (good : Finset I → I → Prop)
    (H : DeletionCondition S good) (w : I → ℝ) (k : ℕ) :
    (∑ j ∈ Finset.range k, removedMass S good H w j) =
      (∑ x ∈ S, w x) - ∑ x ∈ eraseChain S good H k, w x := by
  induction k with
  | zero => simp [eraseChain]
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    unfold removedMass
    ring

theorem terminal_energy (S : Finset I) (good : Finset I → I → Prop)
    (H : DeletionCondition S good) (w : I → ℝ) (hS : S.Nonempty) :
    ∃ x ∈ S, eraseChain S good H (S.card - 1) = {x} ∧
      (∑ j ∈ Finset.range (S.card - 1), removedMass S good H w j) + w x =
        ∑ y ∈ S, w y := by
  obtain ⟨x, hx, hterm⟩ := eraseChain_terminal S good H hS
  refine ⟨x, hx, hterm, ?_⟩
  rw [removedMass_telescope, hterm, Finset.sum_singleton]
  ring

end BHProgressions.DeletionChain

#print axioms BHProgressions.DeletionChain.eraseStep_subset
#print axioms BHProgressions.DeletionChain.eraseStep_spec
#print axioms BHProgressions.DeletionChain.eraseChain_subset
#print axioms BHProgressions.DeletionChain.eraseChain_card
#print axioms BHProgressions.DeletionChain.eraseChain_terminal
#print axioms BHProgressions.DeletionChain.removedMass_spec
#print axioms BHProgressions.DeletionChain.removedMass_telescope
#print axioms BHProgressions.DeletionChain.terminal_energy
