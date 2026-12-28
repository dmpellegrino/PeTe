import RosCount
import RosUnion
import RosBinom
import Mathlib.Data.Finset.Powerset
open Finset
namespace RosWeighted

variable {X I : Type} [Fintype X] [DecidableEq X] [Nonempty X]
  [Fintype I] [DecidableEq I]

/-- Each independent permutation can have its own target set. -/
theorem marked_tuples_varying (S A : I → Finset X) :
    RosUnion.mass (Fintype.piFinset fun i => RosCount.good (S i) (A i)) ≤
      ∏ i, (((A i).card : ℝ) / Fintype.card X) ^ (S i).card := by
  rw [RosUnion.mass, Fintype.card_piFinset, Fintype.card_pi, Nat.cast_prod,
    Nat.cast_prod, ← Finset.prod_div_distrib]
  exact Finset.prod_le_prod
    (fun i _ => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    (fun i _ => RosCount.marked_fraction (S i) (A i))

/-- Nonuniform union bound, retaining every individual probability. -/
theorem mass_biUnion_le_sum {Ω J : Type} [Fintype Ω] [DecidableEq Ω]
    (C : Finset J) (E : J → Finset Ω) :
    RosUnion.mass (C.biUnion E) ≤ ∑ c ∈ C, RosUnion.mass (E c) := by
  have h : ((C.biUnion E).card : ℝ) ≤ ∑ c ∈ C, ((E c).card : ℝ) := by
    exact_mod_cast (Finset.card_biUnion_le (s := C) (t := E))
  unfold RosUnion.mass
  have hh := div_le_div_of_nonneg_right h (Nat.cast_nonneg (Fintype.card Ω) : (0 : ℝ) ≤ Fintype.card Ω)
  simpa only [div_eq_mul_inv, Finset.sum_mul] using hh

/-- Marked sets determined by choices of lists at individual rows. -/
def rowMarks (H : Finset X) (B : X → Finset I) (i : I) : Finset X :=
  H.filter fun s => i ∈ B s

/-- An event determined by prescribed hits at selected rows. -/
def rowEvent (H : Finset X) (B : X → Finset I) (A : I → Finset X) :
    Finset (I → Equiv.Perm X) :=
  Fintype.piFinset fun i => RosCount.good (rowMarks H B i) (A i)

theorem mem_rowEvent_iff {H : Finset X} {B : X → Finset I}
    {A : I → Finset X} {π : I → Equiv.Perm X} :
    π ∈ rowEvent H B A ↔ ∀ s ∈ H, ∀ i ∈ B s, π i s ∈ A i := by
  simp only [rowEvent, Fintype.mem_piFinset, RosCount.mem_good, rowMarks, mem_filter]
  constructor
  · intro h s hs i hi
    exact h i s ⟨hs, hi⟩
  · intro h i s hs
    exact h s hs.1 i hs.2

theorem rowEvent_mass (H : Finset X) (B : X → Finset I) (A : I → Finset X) :
    RosUnion.mass (rowEvent H B A) ≤
      ∏ i, (((A i).card : ℝ) / Fintype.card X) ^ (rowMarks H B i).card :=
  marked_tuples_varying _ _

/-- The column product is precisely the product of the probabilities
of each marked list, over all selected rows. -/
theorem rowMarks_prod (H : Finset X) (B : X → Finset I) (p : I → ℝ) :
    (∏ i, p i ^ (rowMarks H B i).card) =
      ∏ s ∈ H, ∏ i ∈ B s, p i := by
  calc
    _ = ∏ i, ∏ s ∈ H, if i ∈ B s then p i else 1 := by
      apply prod_congr rfl
      intro i hi
      rw [← prod_filter, prod_const, rowMarks]
    _ = ∏ s ∈ H, ∏ i, if i ∈ B s then p i else 1 := prod_comm
    _ = _ := by
      apply prod_congr rfl
      intro s hs
      rw [← prod_filter]
      congr 1
      ext i
      simp

theorem rowEvent_mass_product (H : Finset X) (B : X → Finset I) (A : I → Finset X) :
    RosUnion.mass (rowEvent H B A) ≤
      ∏ s ∈ H, ∏ i ∈ B s, (((A i).card : ℝ) / Fintype.card X) := by
  exact (rowEvent_mass H B A).trans_eq (rowMarks_prod H B _)

/-- Union over arbitrary configurations of marked rows and lists. -/
theorem rowEvents_mass {J : Type} (C : Finset J) (H : Finset X)
    (B : J → X → Finset I) (A : I → Finset X) :
    RosUnion.mass (C.biUnion fun c => rowEvent H (B c) A) ≤
      ∑ c ∈ C, ∏ s ∈ H, ∏ i ∈ B c s, (((A i).card : ℝ) / Fintype.card X) :=
  (mass_biUnion_le_sum C _).trans
    (Finset.sum_le_sum fun c _ => rowEvent_mass_product H (B c) A)

#print axioms rowEvents_mass
end RosWeighted
