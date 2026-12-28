import RosWeightedIncidenceNumeric
open Finset
namespace RosWeighted

/-- The combined target and row union bound for repeated balanced lists,
using the list-level densities rather than the lifted sets. -/
theorem balanced_targetFamilies_mass {M J : ℕ} (hM : 0 < M)
    (l : Fin J → ℕ) (hl : ∀ j, 0 < l j) (hd : ∀ j, l j ∣ M)
    (q : (j : Fin J) → Fin M → Fin (l j))
    (hq : ∀ j a, (univ.filter fun s => q j s = a).card = M/l j)
    (C : Finset ((j : Fin J) → Finset (Fin (l j)))) (b k h : ℕ) (hk : 0 < k)
    (hC : ∀ A ∈ C, ∑ j, (A j).card ≤ b) (hL : ∑ j, l j ≤ M)
    (u : ℝ) (hu : 0 ≤ u)
    (hU : ∀ A ∈ C, ∑ j, ((A j).card : ℝ) / l j ≤ u) :
    letI : Nonempty (Fin M) := ⟨⟨0,hM⟩⟩
    RosUnion.mass (C.biUnion fun A => manyRowsEvent
      (fun j => liftedTarget (q j) (A j)) k h) ≤
      (∑ a ∈ range (b+1), (Nat.choose M a : ℝ)) *
        ((Nat.choose M h : ℝ) * (Real.exp 1*u/k)^(k*h)) := by
  letI : Nonempty (Fin M) := ⟨⟨0,hM⟩⟩
  have hL' : ∑ j, Fintype.card (Fin (l j)) ≤ M := by simpa only [Fintype.card_fin]
  have hh (A : (j : Fin J) → Finset (Fin (l j))) (hA : A ∈ C) :
      ∑ j, (((univ.filter fun s => q j s ∈ A j).card : ℝ) / M) ≤ u := by
    change (∑ j, ((liftedTarget (q j) (A j)).card : ℝ) / M) ≤ u
    simpa only [liftedTarget_density hM (hl _) (hd _) _ (hq _) _] using hU A hA
  exact targetFamilies_mass hM q C b k h hk hC hL' u hu hh

#print axioms balanced_targetFamilies_mass
end RosWeighted
