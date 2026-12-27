import RosCount
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Sigma
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
open Finset

namespace RosMarked
variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
  [DecidableEq I] [DecidableEq J] [DecidableEq K]

/-- A label is (permutation index, block index); k indexes positions in its block. -/
def marked (H : Finset (I × J)) (c : ↥H → Finset K) : Finset (I × J × K) :=
  (univ.sigma c).image fun p => (p.1.val.1, p.1.val.2, p.2)

def marksAt (H : Finset (I × J)) (c : ↥H → Finset K) (i : I) : Finset (J × K) :=
  univ.filter fun x => (i, x) ∈ marked H c

lemma marks_total (H : Finset (I × J)) (c : ↥H → Finset K)
    (r : ℕ) (hc : ∀ l, (c l).card = r) :
    (∑ i, (marksAt H c i).card) = r * H.card := by
  have hm : (marked H c).card = r * H.card := by
    unfold marked
    rw [card_image_of_injective, card_sigma]
    · simp [hc, Nat.mul_comm]
    · rintro ⟨⟨⟨i,j⟩, h⟩, k⟩ ⟨⟨⟨i',j'⟩, h'⟩, k'⟩ e
      simp only [Prod.mk.injEq] at e
      rcases e with ⟨rfl,rfl,rfl⟩
      rfl
  rw [← hm]
  have hf : (univ.filter fun p => p ∈ marked H c) = marked H c := by ext; simp
  exact (show (∑ i, (marksAt H c i).card) =
      (univ.filter fun p => p ∈ marked H c).card from by
        simp only [marksAt, card_filter, Fintype.sum_prod_type]).trans (congrArg card hf)

variable [Nonempty J] [Nonempty K]

theorem fixed_labels (A : Finset (J × K)) (H : Finset (I × J)) (r : ℕ) :
    ((univ.filter fun π : I → Equiv.Perm (J × K) =>
      ∀ l ∈ H, r ≤ (univ.filter fun k : K => π l.1 (l.2,k) ∈ A).card).card : ℝ) /
        Fintype.card (I → Equiv.Perm (J × K)) ≤
      (Nat.choose (Fintype.card K) r : ℝ)^H.card *
        ((A.card : ℝ) / Fintype.card (J × K))^(r * H.card) := by
  let C := Fintype.piFinset fun _ : ↥H => powersetCard r (univ : Finset K)
  have hC : C.card = (Nat.choose (Fintype.card K) r)^H.card := by
    simp [C, Fintype.card_piFinset]
  have bound := RosCount.choices_bound C (marksAt H) A (r * H.card)
    (fun c hc => marks_total H c r (fun l =>
      (mem_powersetCard.mp (Fintype.mem_piFinset.mp hc l)).2))
  rw [hC, Nat.cast_pow] at bound
  refine le_trans (div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)) bound
  refine Nat.cast_le.mpr (card_le_card ?_)
  intro π hπ
  have hπ' := (mem_filter.mp hπ).2
  have chooseMarks (l : ↥H) := exists_subset_card_eq (hπ' l.val l.property)
  choose c hsub hcard using chooseMarks
  have hc : c ∈ C := Fintype.mem_piFinset.mpr fun l =>
    mem_powersetCard.mpr ⟨subset_univ _, hcard l⟩
  refine mem_biUnion.mpr ⟨c, hc, Fintype.mem_piFinset.mpr ?_⟩
  intro i
  apply RosCount.mem_good.mpr
  intro x hx
  obtain ⟨⟨l,k⟩, hlk, he⟩ := mem_image.mp (mem_filter.mp hx).2
  have ha := (mem_filter.mp (hsub l (mem_sigma.mp hlk).2)).2
  simp only [Prod.mk.injEq] at he
  rcases he with ⟨rfl, rfl⟩
  exact ha
#print axioms fixed_labels
end RosMarked
