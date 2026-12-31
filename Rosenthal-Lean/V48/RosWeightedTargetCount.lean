import RosWeightedIncidenceUnion
import Mathlib.Data.Fintype.Sigma
open Finset
namespace RosWeighted
set_option maxHeartbeats 2000000

variable {I : Type} [Fintype I] [DecidableEq I]
  {L : I → Type} [∀ i, Fintype (L i)] [∀ i, DecidableEq (L i)]

/-- Encode a family of targets by a single subset of the disjoint union. -/
def targetEncode (A : (i : I) → Finset (L i)) : Finset (Sigma L) :=
  univ.sigma A

theorem targetEncode_injective :
    Function.Injective (targetEncode : ((i : I) → Finset (L i)) → Finset (Sigma L)) := by
  intro A B h
  funext i
  ext a
  have hh := congrArg (fun T : Finset (Sigma L) => Sigma.mk i a ∈ T) h
  simpa [targetEncode] using Iff.of_eq hh

theorem targetEncode_card (A : (i : I) → Finset (L i)) :
    (targetEncode A).card = ∑ i, (A i).card := card_sigma _ _

def smallSubsets (T : Type) [Fintype T] [DecidableEq T] (b : ℕ) : Finset (Finset T) :=
  (range (b+1)).biUnion fun a => (univ : Finset T).powersetCard a

theorem mem_smallSubsets {T : Type} [Fintype T] [DecidableEq T] (b : ℕ) (A : Finset T) :
    A ∈ smallSubsets T b ↔ A.card ≤ b := by
  simp only [smallSubsets, mem_biUnion, mem_range, mem_powersetCard, subset_univ, true_and]
  constructor
  · rintro ⟨a, ha, rfl⟩
    omega
  · intro h
    exact ⟨A.card, by omega, rfl⟩

theorem smallSubsets_card_le (T : Type) [Fintype T] [DecidableEq T] (b M : ℕ)
    (h : Fintype.card T ≤ M) :
    (smallSubsets T b).card ≤ ∑ a ∈ range (b+1), Nat.choose M a := by
  apply card_biUnion_le.trans
  apply sum_le_sum
  intro a ha
  rw [card_powersetCard, card_univ]
  exact Nat.choose_le_choose a h

/-- Count all families of targets with total cardinality at most b. -/
theorem targetFamilies_card_le (C : Finset ((i : I) → Finset (L i))) (b M : ℕ)
    (hC : ∀ A ∈ C, ∑ i, (A i).card ≤ b) (hM : ∑ i, Fintype.card (L i) ≤ M) :
    C.card ≤ ∑ a ∈ range (b+1), Nat.choose M a := by
  have h := card_le_card_of_injOn (t := smallSubsets (Sigma L) b) targetEncode
    (fun A hA => (mem_smallSubsets b _).mpr (by rw [targetEncode_card]; exact hC A hA))
    (targetEncode_injective.injOn)
  exact h.trans (smallSubsets_card_le _ b M (by rwa [Fintype.card_sigma]))

/-- The union over arbitrary target shapes, including the row-choice factor. -/
theorem targetFamilies_mass {M : ℕ} (hM : 0 < M)
    (q : (i : I) → Fin M → L i)
    (C : Finset ((i : I) → Finset (L i))) (b k h : ℕ) (hk : 0 < k)
    (hC : ∀ A ∈ C, ∑ i, (A i).card ≤ b) (hL : ∑ i, Fintype.card (L i) ≤ M)
    (u : ℝ) (hu : 0 ≤ u)
    (hU : ∀ A ∈ C, ∑ i, (((univ.filter fun s => q i s ∈ A i).card : ℝ) / M) ≤ u) :
    letI : Nonempty (Fin M) := ⟨⟨0,hM⟩⟩
    RosUnion.mass (C.biUnion fun A => manyRowsEvent
      (fun i => univ.filter fun s => q i s ∈ A i) k h) ≤
      (∑ a ∈ range (b+1), (Nat.choose M a : ℝ)) *
        ((Nat.choose M h : ℝ) * (Real.exp 1*u/k)^(k*h)) := by
  letI : Nonempty (Fin M) := ⟨⟨0,hM⟩⟩
  let E : ((i : I) → Finset (L i)) → Finset (I → Equiv.Perm (Fin M)) :=
    fun A => manyRowsEvent (fun i => univ.filter fun s => q i s ∈ A i) k h
  let v : ℝ := (Nat.choose M h : ℝ) * (Real.exp 1*u/k)^(k*h)
  have hv : 0 ≤ v := by dsimp [v]; positivity
  have hE (A : (i : I) → Finset (L i)) (hA : A ∈ C) : RosUnion.mass (E A) ≤ v := by
    have hh : ∑ i, (((univ.filter fun s => q i s ∈ A i).card : ℝ) /
        Fintype.card (Fin M)) ≤ u := by simpa only [Fintype.card_fin] using hU A hA
    have hh' := manyRows_mass (X := Fin M) (I := I) (fun i => univ.filter fun s => q i s ∈ A i) k h hk u hh
    simpa only [Fintype.card_fin] using hh'
  have hc : C.card ≤ ∑ a ∈ range (b+1), Nat.choose M a := targetFamilies_card_le C b M hC hL
  have hc' : (C.card : ℝ) ≤ ∑ a ∈ range (b+1), (Nat.choose M a : ℝ) := by
    exact_mod_cast hc
  change RosUnion.mass (C.biUnion E) ≤ _ * v
  exact (RosUnion.union_bound C E v hE).trans (mul_le_mul_of_nonneg_right hc' hv)

#print axioms targetFamilies_card_le
#print axioms targetFamilies_mass
end RosWeighted
