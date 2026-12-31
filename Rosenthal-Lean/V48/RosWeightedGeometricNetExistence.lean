import RosWeightedGeometricNetPacking
open Finset
namespace RosWeighted
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem geometric_net (R r : ℝ) (hR : 0 ≤ R) (hr : 0 < r) :
    ∃ D : Finset E, (∀ y ∈ D, ‖y‖ ≤ R) ∧
      (∀ x : E, ‖x‖ ≤ R → ∃ y ∈ D, ‖x-y‖ ≤ r) ∧
      (D.card : ℝ) ≤ (1+2*R/r)^Module.finrank ℝ E := by
  classical
  let good := fun S : Finset E => (∀ x ∈ S, ‖x‖ ≤ R) ∧
    (∀ x ∈ S, ∀ y ∈ S, x ≠ y → r ≤ ‖x-y‖)
  let C : Set ℕ := {n | ∃ S : Finset E, S.card = n ∧ good S}
  have hC : C.Nonempty := ⟨0,∅,by simp, by simp [good]⟩
  have hB : BddAbove C := by
    refine ⟨⌈(1+2*R/r)^Module.finrank ℝ E⌉₊,?_⟩
    rintro n ⟨S,rfl,hS,hsep⟩
    exact_mod_cast (geometric_packing S R r hR hr hS hsep).trans (Nat.le_ceil _)
  obtain ⟨D,hcard,hD,hsep⟩ := Nat.sSup_mem hC hB
  refine ⟨D,hD,?_,geometric_packing D R r hR hr hD hsep⟩
  intro x hx
  by_contra! h
  have hxD : x ∉ D := by
    intro hxD
    have ht := h x hxD
    simp at ht
    linarith
  have hinsert : good (insert x D) := by
    constructor
    · intro y hy
      rcases mem_insert.mp hy with rfl|hy
      · exact hx
      · exact hD y hy
    · intro y hy z hz hyz
      rcases mem_insert.mp hy with hy'|hy'
      · subst y
        rcases mem_insert.mp hz with hz'|hz'
        · exact (hyz hz'.symm).elim
        · exact (h z hz').le
      · rcases mem_insert.mp hz with hz'|hz'
        · subst z
          rw [norm_sub_rev]
          exact (h y hy').le
        · exact hsep y hy' z hz' hyz
  have hmem : (insert x D).card ∈ C := ⟨insert x D,rfl,hinsert⟩
  have hle := le_csSup hB hmem
  rw [card_insert_of_not_mem hxD,hcard] at hle
  omega

#print axioms geometric_net
end
end RosWeighted
