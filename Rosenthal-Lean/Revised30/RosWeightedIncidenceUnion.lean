import RosWeightedRepeatedHits
open Finset
namespace RosWeighted
variable {X I : Type} [Fintype X] [DecidableEq X] [Nonempty X]
  [Fintype I] [DecidableEq I]

def manyRowsEvent (A : I → Finset X) (k h : ℕ) : Finset (I → Equiv.Perm X) :=
  ((univ : Finset X).powersetCard h).biUnion fun H => incidenceEvent H A k

theorem mem_manyRowsEvent {A : I → Finset X} {k h : ℕ} {π : I → Equiv.Perm X} :
    π ∈ manyRowsEvent A k h ↔
      h ≤ (univ.filter fun s : X => k ≤ (hitLists A π s).card).card := by
  constructor
  · intro he
    obtain ⟨H, hH, hE⟩ := mem_biUnion.mp he
    rw [← (mem_powersetCard.mp hH).2]
    apply card_le_card
    intro s hs
    exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hE).2 s hs⟩
  · intro he
    obtain ⟨H, hH, hc⟩ := exists_subset_card_eq he
    apply mem_biUnion.mpr
    exact ⟨H, mem_powersetCard.mpr ⟨subset_univ _, hc⟩,
      mem_filter.mpr ⟨mem_univ _, fun s hs => (mem_filter.mp (hH hs)).2⟩⟩

/-- Union over the choice of the h exceptional rows. -/
theorem manyRows_mass (A : I → Finset X) (k h : ℕ) (hk : 0 < k)
    (u : ℝ) (hu : ∑ i, (((A i).card : ℝ) / Fintype.card X) ≤ u) :
    RosUnion.mass (manyRowsEvent A k h) ≤
      (Nat.choose (Fintype.card X) h : ℝ) * (Real.exp 1 * u / k)^(k*h) := by
  unfold manyRowsEvent
  rw [← card_univ (α := X), ← card_powersetCard]
  apply RosUnion.union_bound
  intro H hH
  rw [← (mem_powersetCard.mp hH).2]
  exact incidence_mass_exp H A k hk u (by simpa using hu)

#print axioms manyRows_mass
end RosWeighted
