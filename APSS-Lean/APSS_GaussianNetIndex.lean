import APSS_GaussianLevelAssembly
import APSS_MassNetReduction

open MeasureTheory GaussianMeasure
open scoped BigOperators NNReal
namespace APSS
noncomputable section
set_option maxHeartbeats 1000000

abbrev NetPair (ι : Type*) := Σ _ : Finset ι, (ι → ℝ)

/-- The actual finite set of all connected nonempty supports with a net point. -/
def connectedNetPairs {ι : Type*} [Fintype ι] [DecidableEq ι]
    (N : ι → Finset ι) (P : Finset ι → Finset (ι → ℝ)) : Finset (NetPair ι) := by
  classical
  exact (Finset.univ.filter fun S : Finset ι => S.Nonempty ∧ CutConnected N S).sigma P

theorem mem_connectedNetPairs {ι : Type*} [Fintype ι] [DecidableEq ι]
    (N : ι → Finset ι) (P : Finset ι → Finset (ι → ℝ)) (a : NetPair ι) :
    a ∈ connectedNetPairs N P ↔
      a.1.Nonempty ∧ CutConnected N a.1 ∧ a.2 ∈ P a.1 := by
  classical
  simp [connectedNetPairs, Finset.mem_sigma, and_assoc]

/-- All singleton supports are cut-connected, regardless of the graph. -/
theorem singleton_cutConnected {ι : Type*} [DecidableEq ι]
    (N : ι → Finset ι) (j : ι) : CutConnected N {j} := by
  intro T hT hsub
  rw [Finset.ssubset_singleton_iff.mp hsub] at hT
  exact (Finset.not_nonempty_empty hT).elim

/-- Hence an actual nonempty net on each singleton ensures a nonempty test family. -/
theorem connectedNetPairs_nonempty {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (N : ι → Finset ι) (P : Finset ι → Finset (ι → ℝ))
    (hP : ∀ j : ι, (P {j}).Nonempty) : (connectedNetPairs N P).Nonempty := by
  obtain ⟨j⟩ := (inferInstance : Nonempty ι)
  obtain ⟨z,hz⟩ := hP j
  exact ⟨⟨{j},z⟩,(mem_connectedNetPairs N P _).2
    ⟨Finset.singleton_nonempty j,singleton_cutConnected N j,hz⟩⟩

/-- The size-h fiber is precisely the sigma finset already counted in the band estimate. -/
theorem connectedNetPairs_filter {ι : Type*} [Fintype ι] [DecidableEq ι]
    (N : ι → Finset ι) (P : Finset ι → Finset (ι → ℝ)) {h : ℕ} (hh : 0 < h) :
    ((connectedNetPairs N P).filter fun a => a.1.card = h) =
      (connectedSets N h).sigma P := by
  classical
  ext a
  simp only [Finset.mem_filter,mem_connectedNetPairs,Finset.mem_sigma,
    connectedSets,Finset.mem_powersetCard,Finset.subset_univ,true_and]
  constructor
  · rintro ⟨⟨_,hc,hp⟩,ha⟩
    exact ⟨⟨ha,hc⟩,hp⟩
  · rintro ⟨⟨ha,hc⟩,hp⟩
    exact ⟨⟨Finset.card_pos.mp (ha ▸ hh),hc,hp⟩,ha⟩

abbrev TwoSidedNetPair (m n : ℕ) := NetPair (Fin n) ⊕ NetPair (Fin m)

/-- A single finite index set for both families, with the side preserved. -/
def twoSidedNetPairs {m n : ℕ} (B : Fin m → Fin n → ℝ)
    (Nc : Finset (Fin n) → Finset (Fin n → ℝ))
    (Nr : Finset (Fin m) → Finset (Fin m → ℝ)) : Finset (TwoSidedNetPair m n) :=
  (connectedNetPairs (columnNeighbors B) Nc).disjSum
    (connectedNetPairs (columnNeighbors (fun j i => B i j)) Nr)

def netPairLevel {m n : ℕ} : TwoSidedNetPair m n → ℕ
  | .inl a => a.1.card
  | .inr a => a.1.card

theorem twoSidedNetPairs_level_pos {m n : ℕ} (B : Fin m → Fin n → ℝ)
    (Nc : Finset (Fin n) → Finset (Fin n → ℝ))
    (Nr : Finset (Fin m) → Finset (Fin m → ℝ))
    (a : twoSidedNetPairs B Nc Nr) : 0 < netPairLevel a.val := by
  rcases a with ⟨a,ha⟩
  cases a with
  | inl a =>
    exact Finset.card_pos.mpr ((mem_connectedNetPairs _ _ _).1
      (Finset.inl_mem_disjSum.mp ha)).1
  | inr a =>
    exact Finset.card_pos.mpr ((mem_connectedNetPairs _ _ _).1
      (Finset.inr_mem_disjSum.mp ha)).1

theorem twoSidedNetPairs_filter {m n : ℕ} (B : Fin m → Fin n → ℝ)
    (Nc : Finset (Fin n) → Finset (Fin n → ℝ))
    (Nr : Finset (Fin m) → Finset (Fin m → ℝ))
    {h : ℕ} (hh : 0 < h) :
    ((twoSidedNetPairs B Nc Nr).filter fun a => netPairLevel a = h) =
      ((connectedSets (columnNeighbors B) h).sigma Nc).disjSum
        ((connectedSets (columnNeighbors (fun j i => B i j)) h).sigma Nr) := by
  classical
  ext a
  cases a with
  | inl a =>
    simp only [Finset.mem_filter,twoSidedNetPairs,Finset.inl_mem_disjSum,netPairLevel]
    rw [← connectedNetPairs_filter _ _ hh,Finset.mem_filter]
  | inr a =>
    simp only [Finset.mem_filter,twoSidedNetPairs,Finset.inr_mem_disjSum,netPairLevel]
    rw [← connectedNetPairs_filter _ _ hh,Finset.mem_filter]

/-- Reindexing a finite subset by an arbitrary equivalence to Fin preserves its
level-fiber cardinalities. -/
theorem fin_enum_level_count {α : Type*} (S : Finset α) (level : α → ℕ)
    {M : ℕ} (e : Fin M ≃ S) (h : ℕ) :
    (Finset.univ.filter (fun j => level (e j).val = h)).card =
      (S.filter fun a => level a = h).card := by
  classical
  apply Finset.card_bij (fun j _ => (e j).val)
  · intro j hj
    exact Finset.mem_filter.mpr ⟨(e j).property,(Finset.mem_filter.mp hj).2⟩
  · intro j hj k hk hjk
    exact e.injective (Subtype.ext hjk)
  · intro a ha
    obtain ⟨haS,haL⟩ := Finset.mem_filter.mp ha
    refine ⟨e.symm ⟨a,haS⟩, ?_, ?_⟩
    · simp [haL]
    · simp

/-- The concrete enumeration of the two-sided net tests satisfies the
exponential level-count hypothesis of gaussian_level_maximum. -/
theorem twoSidedNetPairs_count {m n : ℕ} (B : Fin m → Fin n → ℝ)
    (Nc : Finset (Fin n) → Finset (Fin n → ℝ))
    (Nr : Finset (Fin m) → Finset (Fin m → ℝ))
    {q t u L C : ℝ} (hq : 0 < q) (hqt : q ≤ t) (hu : 0 ≤ u)
    (hband : ∀ i j, B i j ≠ 0 → Real.exp (-2*u) ≤ |B i j|)
    (hr : ∀ i, ∑ j, |B i j|^t ≤ 1) (hc : ∀ j, ∑ i, |B i j|^q ≤ 1)
    (hNc : ∀ S : Finset (Fin n), S.Nonempty → (Nc S).card ≤ 5^S.card)
    (hNr : ∀ S : Finset (Fin m), S.Nonempty → (Nr S).card ≤ 5^S.card)
    (hL : (m:ℝ)+(n:ℝ) ≤ Real.exp L) (hC : Real.log 5 + 8*t*u ≤ C*t*u)
    {M : ℕ} (e : Fin M ≃ twoSidedNetPairs B Nc Nr) (h : ℕ) (hh : 0 < h) :
    ((Finset.univ.filter fun j => netPairLevel (e j).val = h).card : ℝ) ≤
        Real.exp (L+C*t*u*(h:ℝ)) := by
  classical
  rw [fin_enum_level_count, twoSidedNetPairs_filter B Nc Nr hh,Finset.card_disjSum,Nat.cast_add]
  apply band_net_count B hq hqt hu hband hr hc h hh Nc Nr _ _ hL hC
  · intro S hS
    have hcard : S.card = h := (Finset.mem_powersetCard.mp
      (Finset.mem_filter.mp hS).1).2
    simpa only [hcard] using hNc S (Finset.card_pos.mp (hcard ▸ hh))
  · intro S hS
    have hcard : S.card = h := (Finset.mem_powersetCard.mp
      (Finset.mem_filter.mp hS).1).2
    simpa only [hcard] using hNr S (Finset.card_pos.mp (hcard ▸ hh))

#print axioms mem_connectedNetPairs
#print axioms singleton_cutConnected
#print axioms connectedNetPairs_nonempty
#print axioms connectedNetPairs_filter
#print axioms twoSidedNetPairs_level_pos
#print axioms twoSidedNetPairs_filter
#print axioms fin_enum_level_count
#print axioms twoSidedNetPairs_count
end
end APSS
