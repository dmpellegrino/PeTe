import RosWeightedRowCombine
import RosWeightedIncidenceTheorem
open Finset
namespace RosWeighted
noncomputable section
variable {I X : Type} [Fintype I] [DecidableEq I]
  [Fintype X] [DecidableEq X] [Nonempty X]

/-- Exact measure of the lift of a bad permutation event when fresh
independent phases are added. -/
theorem phase_lift_mass (E : Finset (I → Equiv.Perm X)) :
    RosUnion.mass (E ×ˢ (univ : Finset (I × X → Fin 4))) = RosUnion.mass E := by
  classical
  unfold RosUnion.mass
  rw [card_product,card_univ,Fintype.card_prod,Nat.cast_mul,Nat.cast_mul]
  have hc : (Fintype.card (I × X → Fin 4):ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  field_simp <;> ring

theorem mass_map_equiv {U V : Type} [Fintype U] [Fintype V] [DecidableEq U] [DecidableEq V]
    (e : U ≃ V) (E : Finset U) : RosUnion.mass (E.map e.toEmbedding) = RosUnion.mass E := by
  unfold RosUnion.mass
  rw [card_map, Fintype.card_congr e]

/-- Combining the separate bad events loses at most the sum of their
probabilities, in particular less than one quarter. -/
theorem join_small_large_events (E : Finset (I → Equiv.Perm X))
    (F : Finset (PhaseSpace I X)) (hE : RosUnion.mass E ≤ 1/8)
    (hF : RosUnion.mass F ≤ 1/15) :
    RosUnion.mass ((E ×ˢ univ) ∪ F) ≤ 1/4 := by
  classical
  have hcard := card_union_le (E ×ˢ (univ : Finset (I × X → Fin 4))) F
  have h1 : RosUnion.mass ((E ×ˢ univ) ∪ F) ≤
      RosUnion.mass (E ×ˢ (univ : Finset (I × X → Fin 4)))+RosUnion.mass F := by
    unfold RosUnion.mass
    rw [← add_div]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    exact_mod_cast hcard
  rw [phase_lift_mass] at h1
  linarith

theorem join_small_large_exists (E : Finset (I → Equiv.Perm X))
    (F : Finset (PhaseSpace I X)) (hE : RosUnion.mass E ≤ 1/8)
    (hF : RosUnion.mass F ≤ 1/15) :
    ∃ ω : PhaseSpace I X, ω.1 ∉ E ∧ ω ∉ F := by
  classical
  let G := (E ×ˢ (univ : Finset (I × X → Fin 4))) ∪ F
  have hg : RosUnion.mass G ≤ 1/4 := join_small_large_events E F hE hF
  have hne : G ≠ univ := by
    intro he
    have hc : (0:ℝ) < Fintype.card (PhaseSpace I X) := by exact_mod_cast Fintype.card_pos
    rw [he,RosUnion.mass,card_univ,div_self hc.ne'] at hg
    norm_num at hg
  obtain ⟨ω,hω⟩ : ∃ ω, ω ∉ G := by
    by_contra! h
    exact hne (eq_univ_of_forall h)
  refine ⟨ω,fun h => hω (mem_union.mpr (Or.inl (mem_product.mpr ⟨h,mem_univ _⟩))),
    fun h => hω (mem_union.mpr (Or.inr h))⟩

#print axioms join_small_large_events
#print axioms join_small_large_exists
end
end RosWeighted
