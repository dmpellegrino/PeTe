import FarmerJohnson.CKLiftSwitchEdges

/-! Uniform cardinal bounds for finite closed neighborhoods in a graph
of bounded degree. -/
namespace FarmerJohnson.CK
noncomputable section
variable {V : Type*} [Fintype V] (G : SimpleGraph V)

def closedNeighbors (u : V) : Finset V := by
  classical exact Finset.univ.filter (fun v => v=u ∨ G.Adj u v)

theorem mem_closedNeighbors (u v : V) :
    v ∈ closedNeighbors G u ↔ v=u ∨ G.Adj u v := by
  classical simp [closedNeighbors]

def nearVertices : ℕ → V → Finset V
  | 0,u => by classical exact {u}
  | k+1,u => by classical exact (closedNeighbors G u).biUnion (nearVertices k)

theorem mem_nearVertices_of_walk (k : ℕ) {u v : V} (p : G.Walk u v) (hp : p.length ≤ k) :
    v ∈ nearVertices G k u := by
  classical
  induction k generalizing u v with
  | zero =>
    have hnil : p.Nil := SimpleGraph.Walk.nil_iff_length_eq.mpr (by omega)
    cases hnil
    simp [nearVertices]
  | succ k ih =>
    cases p with
    | nil =>
      apply Finset.mem_biUnion.mpr
      refine ⟨u,(mem_closedNeighbors G u u).mpr (Or.inl rfl),?_⟩
      exact ih (.nil : G.Walk u u) (by simp)
    | @cons u x v hu p =>
      apply Finset.mem_biUnion.mpr
      refine ⟨x,(mem_closedNeighbors G u x).mpr (Or.inr hu),?_⟩
      exact ih p (by simpa using hp)

theorem nearVertices_card_le (D : ℕ) (hD : ∀ u, (closedNeighbors G u).card ≤ D)
    (k : ℕ) (u : V) : (nearVertices G k u).card ≤ D^k := by
  classical
  induction k generalizing u with
  | zero => simp [nearVertices]
  | succ k ih =>
    rw [nearVertices,pow_succ]
    calc
      _ ≤ ∑ x ∈ closedNeighbors G u, (nearVertices G k x).card := Finset.card_biUnion_le
      _ ≤ ∑ _x ∈ closedNeighbors G u, D^k := Finset.sum_le_sum (fun x _ => ih x)
      _ = (closedNeighbors G u).card * D^k := by simp
      _ ≤ D^k*D := by rw [mul_comm]; exact Nat.mul_le_mul_left _ (hD u)

theorem shortWalk_of_mem_nearVertices (k : ℕ) (u v : V)
    (h : v ∈ nearVertices G k u) : ∃ p : G.Walk u v, p.length ≤ k := by
  classical
  induction k generalizing u v with
  | zero =>
    have hv : v = u := by simpa [nearVertices] using h
    subst v
    exact ⟨.nil,by simp⟩
  | succ k ih =>
    obtain ⟨x,hx,hxv⟩ := Finset.mem_biUnion.mp h
    obtain ⟨p,hp⟩ := ih x v hxv
    rcases (mem_closedNeighbors G u x).mp hx with rfl|hu
    · exact ⟨p,hp.trans (Nat.le_succ k)⟩
    · exact ⟨.cons hu p,by simp; omega⟩

variable {S : Type*} [Fintype S] {n : ℕ}

theorem liftBaseOf_injOn_closedNeighbors (P : PermutationLift S n) (u : LiftVertex S n) :
    Set.InjOn liftBaseOf (closedNeighbors (liftGraph n P) u : Set (LiftVertex S n)) := by
  intro x hx y hy hxy
  rcases (mem_closedNeighbors (liftGraph n P) u x).mp hx with hxu|hx
  · rcases (mem_closedNeighbors (liftGraph n P) u y).mp hy with hyu|hy
    · exact hxu.trans hyu.symm
    · have hb : baseAdj (liftBaseOf u) (liftBaseOf y) := hy.1
      rw [hxu] at hxy
      rw [hxy] at hb
      exact False.elim (baseAdj_irrefl _ hb)
  · rcases (mem_closedNeighbors (liftGraph n P) u y).mp hy with hyu|hy
    · have hb : baseAdj (liftBaseOf u) (liftBaseOf x) := hx.1
      rw [hyu] at hxy
      rw [←hxy] at hb
      exact False.elim (baseAdj_irrefl _ hb)
    · have hxi : x.2.2 = y.2.2 := by
        have hx' : P.perm (liftBaseOf u) (liftBaseOf x) u.2.2 = x.2.2 := hx.2
        have hy' : P.perm (liftBaseOf u) (liftBaseOf y) u.2.2 = y.2.2 := hy.2
        rw [hxy] at hx'
        exact hx'.symm.trans hy'
      have h1 : x.1 = y.1 := congrArg (fun a : LiftBase S => a.1) hxy
      have h2 : x.2.1 = y.2.1 := congrArg (fun a : LiftBase S => a.2) hxy
      exact Prod.ext h1 (Prod.ext h2 hxi)

theorem lift_closedNeighbors_card_le (P : PermutationLift S n) (u : LiftVertex S n) :
    (closedNeighbors (liftGraph n P) u).card ≤ Fintype.card (LiftBase S) := by
  classical
  rw [←Finset.card_image_of_injOn (liftBaseOf_injOn_closedNeighbors P u)]
  exact Finset.card_le_univ _

theorem lift_nearVertices_card_le (P : PermutationLift S n) (k : ℕ) (u : LiftVertex S n) :
    (nearVertices (liftGraph n P) k u).card ≤ Fintype.card (LiftBase S)^k :=
  nearVertices_card_le _ _ (lift_closedNeighbors_card_le P) k u

end
end FarmerJohnson.CK
#print axioms FarmerJohnson.CK.mem_closedNeighbors
#print axioms FarmerJohnson.CK.mem_nearVertices_of_walk
#print axioms FarmerJohnson.CK.nearVertices_card_le
#print axioms FarmerJohnson.CK.shortWalk_of_mem_nearVertices
#print axioms FarmerJohnson.CK.liftBaseOf_injOn_closedNeighbors
#print axioms FarmerJohnson.CK.lift_closedNeighbors_card_le
#print axioms FarmerJohnson.CK.lift_nearVertices_card_le
