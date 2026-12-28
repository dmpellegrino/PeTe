import RosWeightedRowLarge
import RosCount
open Finset
namespace RosWeighted

variable {X : Type} [Fintype X] [DecidableEq X]

def nestedGood (S : Finset X) (A : X → Finset X) : Finset (Equiv.Perm X) :=
  univ.filter fun σ => ∀ j ∈ S, σ j ∈ A j

@[simp] theorem mem_nestedGood {S : Finset X} {A : X → Finset X} {σ : Equiv.Perm X} :
    σ ∈ nestedGood S A ↔ ∀ j ∈ S, σ j ∈ A j := by simp [nestedGood]

/-- Switching proof for different target sets, provided the new target
is contained in all previous targets. -/
theorem nested_switch (S : Finset X) (A : X → Finset X) (i : X) (hi : i ∉ S)
    (hmin : ∀ j ∈ S, A i ⊆ A j) :
    (nestedGood (insert i S) A).card * Fintype.card X ≤
      (nestedGood S A).card * (A i).card := by
  let f : ↥(nestedGood (insert i S) A) × X → ↥(nestedGood S A) × ↥(A i) :=
    fun ⟨σ,j⟩ => (⟨(Equiv.swap i j).trans σ.val, by
      rw [mem_nestedGood]
      intro k hk
      simp only [Equiv.trans_apply,Equiv.swap_apply_def]
      split
      · next h => exact (hi (h ▸ hk)).elim
      · split
        · exact hmin k hk (mem_nestedGood.mp σ.property i (mem_insert_self _ _))
        · exact mem_nestedGood.mp σ.property k (mem_insert_of_mem hk)⟩,
      ⟨σ.val i,mem_nestedGood.mp σ.property i (mem_insert_self _ _)⟩)
  let g : ↥(nestedGood S A) × ↥(A i) → Equiv.Perm X × X :=
    fun ⟨τ,a⟩ => ((Equiv.swap i (τ.val.symm a.val)).trans τ.val, τ.val.symm a.val)
  have inv (σ : ↥(nestedGood (insert i S) A)) (j : X) : g (f (σ,j)) = (σ.val,j) := by
    simp [f,g,← Equiv.trans_assoc]
  have hinj : Function.Injective f := by
    rintro ⟨σ,j⟩ ⟨τ,k⟩ h
    have hh := congrArg g h
    rw [inv,inv] at hh
    exact Prod.ext (Subtype.ext (congrArg Prod.fst hh)) (Prod.mk.inj hh).2
  simpa only [Fintype.card_prod,Fintype.card_coe] using Fintype.card_le_of_injective f hinj

/-- Variable nested targets: joint hit probability is bounded by the
product of the individual densities. -/
theorem nested_positions (S : Finset X) (A : X → Finset X)
    (hchain : ∀ i j, A i ⊆ A j ∨ A j ⊆ A i) :
    (nestedGood S A).card * Fintype.card X ^ S.card ≤
      Fintype.card (Equiv.Perm X) * ∏ i ∈ S, (A i).card := by
  classical
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases hs : S.Nonempty
    · obtain ⟨i,hi,hmin⟩ := exists_min_image S (fun i => (A i).card) hs
      let T := S.erase i
      have hiT : i ∉ T := not_mem_erase _ _
      have hST : insert i T = S := insert_erase hi
      have hsub : T ⊂ S := erase_ssubset hi
      have hmin' : ∀ j ∈ T, A i ⊆ A j := by
        intro j hj
        rcases hchain i j with h | h
        · exact h
        · have hc := hmin j (mem_of_mem_erase hj)
          exact (eq_of_subset_of_card_le h hc) ▸ subset_rfl
      have hh := ih T hsub
      rw [← hST,card_insert_of_not_mem hiT,prod_insert hiT,pow_succ']
      calc
        _ = ((nestedGood (insert i T) A).card * Fintype.card X)*Fintype.card X ^ T.card := by ring
        _ ≤ ((nestedGood T A).card * (A i).card)*Fintype.card X ^ T.card :=
          Nat.mul_le_mul_right _ (nested_switch T A i hiT hmin')
        _ = ((nestedGood T A).card * Fintype.card X ^ T.card)*(A i).card := by ring
        _ ≤ (Fintype.card (Equiv.Perm X)*∏ j ∈ T,(A j).card)*(A i).card :=
          Nat.mul_le_mul_right _ hh
        _ = _ := by ring
    · rw [Finset.not_nonempty_iff_eq_empty.mp hs]
      simp [nestedGood]

theorem nested_fraction [Nonempty X] (S : Finset X) (A : X → Finset X)
    (hchain : ∀ i j, A i ⊆ A j ∨ A j ⊆ A i) :
    ((nestedGood S A).card:ℝ) / Fintype.card (Equiv.Perm X) ≤
      ∏ i ∈ S, ((A i).card:ℝ)/Fintype.card X := by
  have hx : 0 < (Fintype.card X : ℝ) := by exact_mod_cast Fintype.card_pos
  have hp : 0 < (Fintype.card (Equiv.Perm X):ℝ) := by exact_mod_cast Fintype.card_pos
  rw [Finset.prod_div_distrib,prod_const,div_le_div_iff₀ hp (pow_pos hx _),mul_comm (∏ i ∈ S, ((A i).card:ℝ))]
  exact_mod_cast nested_positions S A hchain

#print axioms nested_fraction
end RosWeighted
