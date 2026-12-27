import RosMarked
import RosUnion
open Finset RosUnion
namespace RosExist
variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
  [DecidableEq I] [DecidableEq J] [DecidableEq K] [Nonempty J] [Nonempty K]

def rich (π : I → Equiv.Perm (J × K)) (A : Finset (J × K)) (r : ℕ) : Finset (I × J) :=
  univ.filter fun l => r ≤ (univ.filter fun k : K => π l.1 (l.2,k) ∈ A).card

noncomputable def bound (n M b a r h : ℕ) : ℝ :=
  (n.choose a : ℝ) * ((M.choose h : ℝ) * ((b.choose r : ℝ)^h * ((a:ℝ)/n)^(r*h)))

theorem exceptional (a r h : ℕ) :
    mass (risk (rich (I:=I) (J:=J) (K:=K)) a r h) ≤
    bound (Fintype.card (J × K)) (Fintype.card (I × J)) (Fintype.card K) a r h := by
  apply risk_bound
  intro A ha H hh
  have ht := RosMarked.fixed_labels A H r
  rw [ha,hh] at ht
  have he : ∀ π : I → Equiv.Perm (J × K), H ⊆ rich π A r ↔
      ∀ l ∈ H, r ≤ (univ.filter fun k : K => π l.1 (l.2,k) ∈ A).card := by
    intro π
    simp only [Finset.subset_iff, rich, mem_filter, mem_univ, true_and]
  simp only [he, mass]
  exact ht

theorem partitions (P : Finset (ℕ × ℕ)) (h : ℕ → ℕ → ℕ) (δ : ℝ)
    (hδ : P.card * δ < 1)
    (hb : ∀ t ∈ P, bound (Fintype.card (J × K)) (Fintype.card (I × J))
       (Fintype.card K) t.1 t.2 (h t.1 t.2) ≤ δ) :
    ∃ π : I → Equiv.Perm (J × K), ∀ A : Finset (J × K), ∀ r,
      (A.card,r) ∈ P → (rich π A r).card < h A.card r :=
  simultaneous rich P h δ hδ (fun t ht => (exceptional _ _ _).trans (hb t ht))
#print axioms partitions
end RosExist
