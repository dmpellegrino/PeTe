import RosWeightedMarked
import Mathlib.Algebra.BigOperators.Ring.Finset
open Finset
namespace RosWeighted

variable {X I : Type} [Fintype X] [DecidableEq X] [Nonempty X]
  [Fintype I] [DecidableEq I]

def hitLists (A : I → Finset X) (π : I → Equiv.Perm X) (s : X) : Finset I :=
  univ.filter fun i => π i s ∈ A i

def incidenceEvent (H : Finset X) (A : I → Finset X) (k : ℕ) :
    Finset (I → Equiv.Perm X) :=
  univ.filter fun π => ∀ s ∈ H, k ≤ (hitLists A π s).card

def choicesAt (H : Finset X) (k : ℕ) (s : X) : Finset (Finset I) :=
  if s ∈ H then (univ : Finset I).powersetCard k else {∅}

noncomputable def elementaryMass (p : I → ℝ) (k : ℕ) : ℝ :=
  ∑ B ∈ (univ : Finset I).powersetCard k, ∏ i ∈ B, p i

theorem incidence_subset_marked (H : Finset X) (A : I → Finset X) (k : ℕ) :
    incidenceEvent H A k ⊆
      (Fintype.piFinset (choicesAt H k)).biUnion fun B => rowEvent H B A := by
  classical
  intro π hπ
  have h : ∀ s ∈ H, ∃ B : Finset I, B ⊆ hitLists A π s ∧ B.card = k := by
    intro s hs
    exact exists_subset_card_eq ((mem_filter.mp hπ).2 s hs)
  let B : X → Finset I := fun s => if hs : s ∈ H then Classical.choose (h s hs) else ∅
  have hB : ∀ s (hs : s ∈ H), B s ⊆ hitLists A π s ∧ (B s).card = k := by
    intro s hs
    simpa [B, hs] using Classical.choose_spec (h s hs)
  apply mem_biUnion.mpr
  refine ⟨B, Fintype.mem_piFinset.mpr ?_, mem_rowEvent_iff.mpr ?_⟩
  · intro s
    by_cases hs : s ∈ H
    · simpa [choicesAt, hs, mem_powersetCard] using (hB s hs).2
    · simp [choicesAt, B, hs]
  · intro s hs i hi
    exact (mem_filter.mp ((hB s hs).1 hi)).2

theorem mass_mono {Ω : Type} [Fintype Ω] [DecidableEq Ω] {A B : Finset Ω}
    (h : A ⊆ B) : RosUnion.mass A ≤ RosUnion.mass B :=
  div_le_div_of_nonneg_right (by exact_mod_cast card_le_card h) (Nat.cast_nonneg _)

/-- Incidence probability for fixed sets and rows, with exact elementary
symmetric sums, before the numerical factorial estimate. -/
theorem incidence_mass_elementary (H : Finset X) (A : I → Finset X) (k : ℕ) :
    RosUnion.mass (incidenceEvent H A k) ≤
      elementaryMass (fun i => ((A i).card : ℝ) / Fintype.card X) k ^ H.card := by
  classical
  let p : I → ℝ := fun i => ((A i).card : ℝ) / Fintype.card X
  let C := Fintype.piFinset (choicesAt H k : X → Finset (Finset I))
  have h := (mass_mono (incidence_subset_marked H A k)).trans
    (rowEvents_mass C H (fun B => B) A)
  refine h.trans_eq ?_
  calc
    (∑ B ∈ C, ∏ s ∈ H, ∏ i ∈ B s, p i) =
        ∑ B ∈ C, ∏ s : X, if s ∈ H then (∏ i ∈ B s, p i) else 1 := by
          apply sum_congr rfl
          intro B hB
          rw [← prod_filter]
          simp
    _ = ∏ s : X, ∑ B ∈ choicesAt H k s,
          if s ∈ H then (∏ i ∈ B, p i) else 1 := by
          exact (Finset.prod_univ_sum (choicesAt H k) (fun s B => if s ∈ H then (∏ i ∈ B, p i) else (1 : ℝ))).symm
    _ = ∏ s : X, if s ∈ H then elementaryMass p k else 1 := by
          apply prod_congr rfl
          intro s hs
          by_cases hmem : s ∈ H <;> simp [choicesAt, hmem, elementaryMass]
    _ = _ := by
          rw [← prod_filter]
          simp [prod_const, p]

#print axioms incidence_mass_elementary
end RosWeighted
