import FarmerJohnson.CKLiftExistenceReduction
namespace FarmerJohnson.CK
noncomputable section
variable {V : Type*} [Fintype V]
open SimpleGraph

def reachComponent (G : SimpleGraph V) (v : V) : Finset V := by
  classical
  exact Finset.univ.filter (G.Reachable v)

theorem mem_reachComponent (G : SimpleGraph V) (v u : V) :
    u ∈ reachComponent G v ↔ G.Reachable v u := by
  classical
  simp [reachComponent]

theorem component_card_gt_half (G : SimpleGraph V) (h : ℝ) (hh : 0<h)
    (hexp : ∀ A : Finset V, A.Nonempty → 2*A.card ≤ Fintype.card V →
      h*(A.card:ℝ) ≤ (boundaryCount G.Adj A:ℝ)) (v : V) :
    2*(reachComponent G v).card > Fintype.card V := by
  classical
  let A := reachComponent G v
  have hv : v ∈ A := (mem_reachComponent G v v).mpr (Reachable.refl _)
  have hsub : closedNbrs G.Adj A ⊆ A := by
    intro u hu
    rcases (mem_closedNbrs G.Adj A u).mp hu with hmem|⟨w,hw,hadj⟩
    · exact hmem
    · exact (mem_reachComponent G v u).mpr
        (((mem_reachComponent G v w).mp hw).trans hadj.symm.reachable)
  have hz : outsideNbrs G.Adj A = ∅ := by
    unfold outsideNbrs
    exact Finset.sdiff_eq_empty_iff_subset.mpr hsub
  have hbc : boundaryCount G.Adj A = 0 := by rw [boundaryCount,hz]; simp
  by_contra! hhalf
  have hpos : (0:ℝ)<A.card := by exact_mod_cast Finset.card_pos.mpr ⟨v,hv⟩
  have hb := hexp A ⟨v,hv⟩ hhalf
  rw [hbc] at hb
  exact (not_le_of_gt (mul_pos hh hpos)) (by simpa using hb)

theorem preconnected_of_edge_expansion (G : SimpleGraph V) (h : ℝ) (hh : 0<h)
    (hexp : ∀ A : Finset V, A.Nonempty → 2*A.card ≤ Fintype.card V →
      h*(A.card:ℝ) ≤ (boundaryCount G.Adj A:ℝ)) : G.Preconnected := by
  classical
  intro a b
  by_contra hbad
  let A := reachComponent G a
  let B := reachComponent G b
  have hdis : Disjoint A B := Finset.disjoint_left.mpr (fun u hu hv =>
    hbad (((mem_reachComponent G a u).mp hu).trans ((mem_reachComponent G b u).mp hv).symm))
  have hA : 2*A.card > Fintype.card V := component_card_gt_half G h hh hexp a
  have hB : 2*B.card > Fintype.card V := component_card_gt_half G h hh hexp b
  have hc := Finset.card_le_univ (A∪B)
  rw [Finset.card_union_of_disjoint hdis] at hc
  omega

variable {S : Type*} {n : ℕ}
def verticalGraph (P : PermutationLift S n) (x : S) : SimpleGraph (LiftFiber n) where
  Adj := verticalAdj n P x
  symm := fun _ _ => verticalAdj_symm n P x
  loopless := fun _ ha => ha.1 rfl

def fiberHom (P : PermutationLift S n) (x : S) :
    verticalGraph P x →g liftGraph n P where
  toFun a := (x,a)
  map_rel' h := (verticalAdj_iff_lift n P x _ _).mp h

theorem lift_preconnected_of_fiber_expansion (P : PermutationLift S n) (h : ℝ)
    (hh : 0<h) (he : ∀ x : S, fiberExpanded P x h) :
    (liftGraph n P).Preconnected := by
  intro a b
  obtain ⟨x,u⟩ := a
  obtain ⟨y,v⟩ := b
  have hconn (z : S) : (verticalGraph P z).Preconnected :=
    preconnected_of_edge_expansion (verticalGraph P z) h hh (he z)
  by_cases hxy : x=y
  · subst y
    exact (hconn x u v).map (fiberHom P x)
  · let u' := horizontalMatching n P x y u
    have h1 : (liftGraph n P).Adj (x,u) (y,u') := matching_is_edge n P x y hxy u
    exact h1.reachable.trans ((hconn y u' v).map (fiberHom P y))
end
end FarmerJohnson.CK
#print axioms FarmerJohnson.CK.mem_reachComponent
#print axioms FarmerJohnson.CK.component_card_gt_half
#print axioms FarmerJohnson.CK.preconnected_of_edge_expansion
#print axioms FarmerJohnson.CK.lift_preconnected_of_fiber_expansion
