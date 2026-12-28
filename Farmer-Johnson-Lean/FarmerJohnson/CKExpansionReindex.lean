import FarmerJohnson.CKLiftExistenceReduction
import Mathlib.Logic.Equiv.Fin.Basic

/-! Closed neighborhoods and cubic expansion are invariant under
finite equivalence, in particular under numbering lift fibers. -/
namespace FarmerJohnson.CK
noncomputable section
variable {V W : Type*} [Fintype V] [Fintype W]

omit [Fintype V] [Fintype W] in
theorem mem_map_equiv_iff (e : W ≃ V) (A : Finset W) (w : W) :
    e w ∈ A.map e.toEmbedding ↔ w ∈ A := by
  classical
  constructor
  · intro h
    obtain ⟨u,hu,huw⟩ := Finset.mem_map.mp h
    exact e.injective huw ▸ hu
  · intro h
    exact Finset.mem_map.mpr ⟨w,h,rfl⟩

theorem closedNbrs_map_equiv (e : W ≃ V) (adj : V → V → Prop) (A : Finset W) :
    (closedNbrs (fun u v => adj (e u) (e v)) A).map e.toEmbedding =
      closedNbrs adj (A.map e.toEmbedding) := by
  classical
  ext v
  obtain ⟨w,rfl⟩ := e.surjective v
  rw [mem_map_equiv_iff,mem_closedNbrs,mem_closedNbrs,mem_map_equiv_iff]
  constructor
  · rintro (hw | ⟨u,hu,hadj⟩)
    · exact Or.inl hw
    · exact Or.inr ⟨e u,(mem_map_equiv_iff e A u).mpr hu,hadj⟩
  · rintro (hw | ⟨v,hv,hadj⟩)
    · exact Or.inl hw
    · obtain ⟨u,rfl⟩ := e.surjective v
      exact Or.inr ⟨u,(mem_map_equiv_iff e A u).mp hv,hadj⟩

theorem closedNbrs_card_equiv (e : W ≃ V) (adj : V → V → Prop) (A : Finset W) :
    (closedNbrs (fun u v => adj (e u) (e v)) A).card =
      (closedNbrs adj (A.map e.toEmbedding)).card := by
  rw [← closedNbrs_map_equiv e adj A,Finset.card_map]

theorem closedNbrs_growth_equiv (e : W ≃ V) (adj : V → V → Prop) (q : ℝ)
    (h : ∀ A : Finset V, 2*A.card ≤ Fintype.card V →
      q*(A.card:ℝ) ≤ ((closedNbrs adj A).card:ℝ)) :
    ∀ A : Finset W, 2*A.card ≤ Fintype.card W →
      q*(A.card:ℝ) ≤ ((closedNbrs (fun u v => adj (e u) (e v)) A).card:ℝ) := by
  intro A hA
  have hc := Fintype.card_congr e
  have H := h (A.map e.toEmbedding) (by rwa [Finset.card_map,← hc])
  rwa [Finset.card_map,← closedNbrs_card_equiv] at H

variable {S : Type*} {n : ℕ}

def numberedLiftFiber (n : ℕ) : Fin (4*n) ≃ LiftFiber n :=
  finProdFinEquiv.symm

theorem numbered_fiber_expansion (P : PermutationLift S n) (x : S) (h : ℝ)
    (hexp : fiberExpanded P x h) :
    ∀ A : Finset (Fin (4*n)), 2*A.card ≤ 4*n →
      (1+h/3)*(A.card:ℝ) ≤
        ((closedNbrs (fun u v => verticalAdj n P x (numberedLiftFiber n u) (numberedLiftFiber n v)) A).card:ℝ) := by
  intro A hA
  exact closedNbrs_growth_equiv (numberedLiftFiber n) (verticalAdj n P x) (1+h/3)
    (cubic_edge_expansion_neighborhood _ h (fun v => (vertical_degree n P x v).le) hexp)
    A (by simpa using hA)

end
end FarmerJohnson.CK
#print axioms FarmerJohnson.CK.mem_map_equiv_iff
#print axioms FarmerJohnson.CK.closedNbrs_map_equiv
#print axioms FarmerJohnson.CK.closedNbrs_card_equiv
#print axioms FarmerJohnson.CK.closedNbrs_growth_equiv
#print axioms FarmerJohnson.CK.numbered_fiber_expansion
