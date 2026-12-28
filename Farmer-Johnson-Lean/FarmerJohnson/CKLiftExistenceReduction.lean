import FarmerJohnson.CKLiftEvent
import Mathlib.Data.Fintype.Perm

/-! Exact finite-random-lift existence reduction; asymptotic laws
are explicit hypotheses, not axioms. -/
open scoped BigOperators ENat
open Filter Topology
namespace FarmerJohnson.CK
noncomputable section
variable {S : Type*} [Fintype S]
instance liftAssignmentFintype (n : ℕ) : Fintype (LiftAssignments S n) := by
  classical
  unfold LiftAssignments
  infer_instance

def fiberExpanded {n : ℕ} (P : PermutationLift S n) (x : S) (h : ℝ) : Prop :=
  ∀ A : Finset (LiftFiber n), A.Nonempty →
      2*A.card ≤ Fintype.card (LiftFiber n) →
      h*(A.card:ℝ) ≤ (boundaryCount (verticalAdj n P x) A:ℝ)

def highGirthEvent (S : Type*) [Fintype S] (n m : ℕ) (ξ : LiftAssignments S n) : Prop :=
  (m:ℕ∞) < (liftGraph n (assignmentLift ξ)).egirth

def badExpansionEvent (S : Type*) [Fintype S] (n : ℕ) (x : S) (h : ℝ)
    (ξ : LiftAssignments S n) : Prop :=
  ¬ fiberExpanded (assignmentLift ξ) x h

theorem large_girth_expanding_lift_of_event_limits
    (m : ℕ) (h c : ℝ) (hc : 0 < c)
    (hg : Tendsto (fun n : ℕ => finiteEventMass (highGirthEvent S n m)) atTop (𝓝 c))
    (he : ∀ x : S, Tendsto (fun n : ℕ => finiteEventMass (badExpansionEvent S n x h)) atTop (𝓝 0)) :
    ∃ n : ℕ, 0<n ∧ ∃ P : PermutationLift S n,
      (m:ℕ∞) < (liftGraph n P).egirth ∧ ∀ x : S, fiberExpanded P x h := by
  classical
  have hsum : Tendsto (fun n : ℕ => ∑ x : S, finiteEventMass (badExpansionEvent S n x h))
      atTop (𝓝 0) := by
    simpa using (tendsto_finset_sum Finset.univ (fun x _ => he x))
  have hlt := hsum.eventually_lt hg hc
  obtain ⟨N,hN⟩ := eventually_atTop.1 hlt
  let n := N+1
  obtain ⟨ξ,hG,hE⟩ := finiteEventMass_intersection (highGirthEvent S n m)
    (fun x => badExpansionEvent S n x h) (hN n (by dsimp [n]; omega))
  refine ⟨n,by dsimp [n]; omega,assignmentLift ξ,hG,?_⟩
  intro x
  exact not_not.mp (hE x)

end
end FarmerJohnson.CK
#print axioms FarmerJohnson.CK.large_girth_expanding_lift_of_event_limits
