import FarmerJohnson.IntegralGraphTarget
import Mathlib.Topology.MetricSpace.Pseudo.Basic
import Mathlib.Data.Set.Finite.Lemmas
open scoped BigOperators
namespace FarmerJohnson.IntegralBlock
noncomputable section
variable {X : Type*} [MetricSpace X]

/-- Every compact metric subset admits a finite separated net with the
same separation and covering radius. -/
theorem compact_separated_net (s : Set X) (hS : IsCompact s) (δ : ℝ) (hδ : 0 < δ) :
    ∃ u : Finset X, (↑u : Set X) ⊆ s ∧
      (∀ x ∈ u, ∀ y ∈ u, x ≠ y → δ ≤ dist x y) ∧
      ∀ x ∈ s, ∃ y ∈ u, dist x y < δ := by
  classical
  obtain ⟨t,hts,htfin,hcov⟩ := hS.finite_cover_balls (show 0 < δ/3 by positivity)
  let C : Set (Finset X) := {u | (↑u : Set X) ⊆ s ∧
      ∀ x ∈ u, ∀ y ∈ u, x ≠ y → δ ≤ dist x y}
  have hb (u : Finset X) (hu : u ∈ C) : u.card ≤ htfin.toFinset.card := by
    letI : Fintype t := htfin.fintype
    have hchoose (x : u) : ∃ y : t, dist x.val y.val < δ/3 := by
      have hx := hcov (hu.1 x.property)
      obtain ⟨y,hy⟩ := Set.mem_iUnion.1 hx
      obtain ⟨hyt,hyb⟩ := Set.mem_iUnion.1 hy
      exact ⟨⟨y,hyt⟩,hyb⟩
    choose f hf using hchoose
    have hinj : Function.Injective f := by
      intro x y he
      apply Subtype.ext
      by_contra hn
      have hxy := hu.2 x.val x.property y.val y.property hn
      have h1 := hf x
      have h2 := hf y
      rw [← he] at h2
      have htri := dist_triangle x.val (f x).val y.val
      rw [dist_comm (f x).val y.val] at htri
      linarith
    have hcard := Fintype.card_le_of_injective f hinj
    simpa [Fintype.card_coe, Set.Finite.card_toFinset] using hcard
  have hfin : (Finset.card '' C).Finite := (Set.finite_le_nat htfin.toFinset.card).subset (by
    rintro n ⟨u,hu,rfl⟩
    exact hb u hu)
  obtain ⟨u,hu,hm⟩ := Set.Finite.exists_maximal_wrt' Finset.card C hfin ⟨∅,by simp [C]⟩
  refine ⟨u,hu.1,hu.2,?_⟩
  intro x hx
  by_contra! hn
  have hxnu : x ∉ u := by
    intro hxu
    have hh := hn x hxu
    simp at hh
    linarith
  have hi : insert x u ∈ C := by
    refine ⟨?_,?_⟩
    · intro y hy
      have hy' := Finset.mem_insert.mp hy
      rcases hy' with rfl|hy'
      · exact hx
      · exact hu.1 hy'
    · intro a ha b hb hab
      rcases Finset.mem_insert.mp ha with rfl|ha'
      · rcases Finset.mem_insert.mp hb with rfl|hb'
        · exact (hab rfl).elim
        · exact hn b hb'
      · rcases Finset.mem_insert.mp hb with rfl|hb'
        · rw [dist_comm]
          exact hn a ha'
        · exact hu.2 a ha' b hb' hab
  have he := hm (insert x u) hi (by simp [hxnu])
  simp [hxnu] at he
end
end FarmerJohnson.IntegralBlock
#print axioms FarmerJohnson.IntegralBlock.compact_separated_net
