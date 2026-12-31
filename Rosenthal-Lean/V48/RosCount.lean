import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Counting the permutations that send a collection of marked positions into A.
The switching argument avoids the falling-factorial ratio and also works for |S| > |A|. -/
namespace RosCount
open Finset
variable {X : Type*} [Fintype X] [DecidableEq X]

def good (S A : Finset X) : Finset (Equiv.Perm X) :=
  univ.filter fun σ => ∀ j ∈ S, σ j ∈ A

@[simp] lemma mem_good {S A : Finset X} {σ : Equiv.Perm X} :
    σ ∈ good S A ↔ ∀ j ∈ S, σ j ∈ A := by simp [good]

theorem switch_bound (S A : Finset X) (i : X) (hi : i ∉ S) :
    (good (insert i S) A).card * Fintype.card X ≤ (good S A).card * A.card := by
  let f : ↥(good (insert i S) A) × X → ↥(good S A) × ↥A :=
    fun ⟨σ, j⟩ => (⟨(Equiv.swap i j).trans σ.val, by
      rw [mem_good]
      intro k hk
      apply mem_good.mp σ.property
      simp only [Equiv.swap_apply_def]
      split
      · next h => exact (hi (h ▸ hk)).elim
      · split
        · exact mem_insert_self _ _
        · exact mem_insert_of_mem hk⟩, ⟨σ.val i, mem_good.mp σ.property i (mem_insert_self _ _)⟩)
  let g : ↥(good S A) × ↥A → Equiv.Perm X × X :=
    fun ⟨τ,a⟩ => ((Equiv.swap i (τ.val.symm a.val)).trans τ.val, τ.val.symm a.val)
  have inv (σ : ↥(good (insert i S) A)) (j : X) : g (f (σ,j)) = (σ.val,j) := by
    simp [f, g, ← Equiv.trans_assoc]
  have hinj : Function.Injective f := by
    rintro ⟨σ,j⟩ ⟨τ,k⟩ h
    have hh := congrArg g h
    rw [inv, inv] at hh
    exact Prod.ext (Subtype.ext (congrArg Prod.fst hh)) (Prod.mk.inj hh).2
  simpa only [Fintype.card_prod, Fintype.card_coe] using Fintype.card_le_of_injective f hinj

theorem marked_positions (S A : Finset X) :
    (good S A).card * Fintype.card X ^ S.card ≤
      Fintype.card (Equiv.Perm X) * A.card ^ S.card := by
  induction S using Finset.induction_on with
  | empty => simp [good]
  | @insert i S hi ih =>
    rw [card_insert_of_not_mem hi, pow_succ', pow_succ, ← mul_assoc, ← mul_assoc]
    calc
      _ ≤ ((good S A).card * A.card) * Fintype.card X ^ S.card :=
        Nat.mul_le_mul_right _ (switch_bound S A i hi)
      _ = ((good S A).card * Fintype.card X ^ S.card) * A.card := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ ih

theorem marked_fraction [Nonempty X] (S A : Finset X) :
    ((good S A).card : ℝ) / Fintype.card (Equiv.Perm X) ≤
    ((A.card : ℝ) / Fintype.card X) ^ S.card := by
  have hx : 0 < (Fintype.card X : ℝ) := by exact_mod_cast Fintype.card_pos
  have hp : 0 < (Fintype.card (Equiv.Perm X) : ℝ) := by exact_mod_cast Fintype.card_pos
  rw [div_pow, div_le_div_iff₀ hp (pow_pos hx _), mul_comm ((A.card : ℝ) ^ _)]
  exact_mod_cast marked_positions S A
#print axioms marked_fraction

theorem marked_tuples [Nonempty X] {I : Type*} [Fintype I] [DecidableEq I]
    (S : I → Finset X) (A : Finset X) :
    ((Fintype.piFinset fun i => good (S i) A).card : ℝ) /
      Fintype.card (I → Equiv.Perm X) ≤
      ((A.card : ℝ) / Fintype.card X) ^ (∑ i, (S i).card) := by
  rw [Fintype.card_piFinset, Fintype.card_pi, Nat.cast_prod, Nat.cast_prod,
    ← Finset.prod_div_distrib, ← Finset.prod_pow_eq_pow_sum]
  exact Finset.prod_le_prod (fun i _ => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    (fun i _ => marked_fraction (S i) A)
#print axioms marked_tuples

/-- Union over choices of marked positions, with a common number t of marks
(e.g. t = r*h for r marks in each of h selected blocks). -/
theorem choices_bound [Nonempty X] {I J : Type*} [Fintype I] [DecidableEq I]
    (C : Finset J) (S : J → I → Finset X) (A : Finset X)
    (t : ℕ) (ht : ∀ c ∈ C, ∑ i, (S c i).card = t) :
    ((C.biUnion fun c => Fintype.piFinset fun i => good (S c i) A).card : ℝ) /
      Fintype.card (I → Equiv.Perm X) ≤
      C.card * ((A.card : ℝ) / Fintype.card X) ^ t := by
  let E := fun c => Fintype.piFinset fun i => good (S c i) A
  have h : ((C.biUnion E).card : ℝ) ≤ ∑ c ∈ C, ((E c).card : ℝ) := by
    exact_mod_cast (Finset.card_biUnion_le (s := C) (t := E))
  refine (div_le_div_of_nonneg_right h (Nat.cast_nonneg _)).trans ?_
  rw [div_eq_mul_inv, Finset.sum_mul]
  have H := Finset.sum_le_sum (s := C) (f := fun c => ((E c).card : ℝ) /
    Fintype.card (I → Equiv.Perm X)) (g := fun _ => ((A.card : ℝ) / Fintype.card X) ^ t)
    (fun c hc => by rw [← ht c hc]; exact marked_tuples (S c) A)
  simpa [div_eq_mul_inv] using H
#print axioms choices_bound
end RosCount
