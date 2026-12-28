import FarmerJohnson.ParityFibers

/-! Distance separation between distinct parity fibers. The proof
uses induction deleting a nonzero edge incident on the first odd
vertex, so the remaining boundary has the other endpoint as its new
odd vertex. This proves the metric path bound without any graph API. -/

open scoped BigOperators
namespace FarmerJohnson.ParityFibers
variable {V : Type*} [Fintype V] [LinearOrder V] [PseudoMetricSpace V]

theorem bit_cases (a : ZMod 2) : a=0 ∨ a=1 := by
  revert a
  decide

noncomputable def activeEdges (u : Cube V) : Finset (Edge V) :=
  Finset.univ.filter (fun e => u e ≠ 0)

omit [PseudoMetricSpace V] in
theorem mem_activeEdges (u : Cube V) (e : Edge V) :
    e ∈ activeEdges u ↔ u e ≠ 0 := by
  simp [activeEdges]

omit [PseudoMetricSpace V] in
theorem active_toggle_erase (u : Cube V) (e : Edge V) (he : e ∈ activeEdges u) :
    activeEdges (toggle e u) = (activeEdges u).erase e := by
  classical
  have hu : u e = 1 := (bit_cases (u e)).resolve_left ((mem_activeEdges u e).mp he)
  ext f
  by_cases hf : f=e
  · subst f
    simp [activeEdges,toggle,hu,double_zero]
  · simp [activeEdges,toggle,hf]

noncomputable def edgeMass (u : Cube V) : ℝ :=
  ∑ e ∈ activeEdges u, edgeWeight e

theorem edgeMass_nonneg (u : Cube V) : 0 ≤ edgeMass u :=
  Finset.sum_nonneg fun _ _ => dist_nonneg

theorem edgeMass_toggle (u : Cube V) (e : Edge V) (he : e ∈ activeEdges u) :
    edgeMass (toggle e u) + edgeWeight e = edgeMass u := by
  classical
  unfold edgeMass
  rw [active_toggle_erase u e he]
  exact Finset.sum_erase_add _ _ he

/-- A nonzero boundary at x supplies a positive bit on an incident
edge and identifies its other endpoint z. -/
theorem incident_active_edge (u : Cube V) (x : V) (hx : boundary u x ≠ 0) :
    ∃ e ∈ activeEdges u, ∃ z : V,
      (∀ v, incidence e v = delta x v + delta z v) ∧ edgeWeight e = dist x z := by
  have ht : ∃ e : Edge V, u e * incidence e x ≠ 0 := by
    by_contra! h
    exact hx (by simp [boundary,h])
  obtain ⟨e,he⟩ := ht
  have hu : u e ≠ 0 := fun hz => he (by simp [hz])
  have hi : incidence e x ≠ 0 := fun hz => he (by simp [hz])
  have hxside : x=e.val.1 ∨ x=e.val.2 := by
    by_contra! h
    exact hi (by simp [incidence,h.1,h.2])
  rcases hxside with hxside|hxside
  · refine ⟨e,(mem_activeEdges u e).mpr hu,e.val.2,?_,?_⟩
    · intro v
      rw [hxside]
      rfl
    · rw [hxside]
      rfl
  · refine ⟨e,(mem_activeEdges u e).mpr hu,e.val.1,?_,?_⟩
    · intro v
      rw [hxside]
      unfold incidence delta
      exact add_comm _ _
    · rw [hxside,dist_comm]
      rfl

/-- If the boundary has its two odd vertices at x,y, then the sum of
weights of active edges is at least d(x,y). -/
theorem edgeMass_ge_dist_aux (n : ℕ) :
    ∀ (u : Cube V) (x y : V),
      (∀ v, boundary u v = delta x v + delta y v) →
      (activeEdges u).card ≤ n → dist x y ≤ edgeMass u := by
  induction n with
  | zero =>
    intro u x y hb hn
    by_cases hxy : x=y
    · rw [hxy,dist_self]
      exact edgeMass_nonneg u
    · have hx : boundary u x ≠ 0 := by
        rw [hb]
        simp [delta,hxy]
      obtain ⟨e,he,_,_,_⟩ := incident_active_edge u x hx
      have hp := Finset.card_pos.mpr ⟨e,he⟩
      omega
  | succ n ih =>
    intro u x y hb hn
    by_cases hxy : x=y
    · rw [hxy,dist_self]
      exact edgeMass_nonneg u
    · have hx : boundary u x ≠ 0 := by
        rw [hb]
        simp [delta,hxy]
      obtain ⟨e,he,z,hinc,hw⟩ := incident_active_edge u x hx
      have hnew : ∀ v, boundary (toggle e u) v = delta z v + delta y v := by
        intro v
        rw [boundary_toggle,hb,hinc]
        calc
          delta x v+delta y v+(delta x v+delta z v) =
              (delta x v+delta x v)+(delta z v+delta y v) := by ring
          _ = _ := by rw [double_zero,zero_add]
      have hcard : (activeEdges (toggle e u)).card ≤ n := by
        rw [active_toggle_erase u e he, Finset.card_erase_of_mem he]
        have hp := Finset.card_pos.mpr ⟨e,he⟩
        omega
      have hd := ih (toggle e u) z y hnew hcard
      have hmass := edgeMass_toggle u e he
      rw [hw] at hmass
      linarith [dist_triangle x z y]

theorem edgeMass_ge_dist (u : Cube V) (x y : V)
    (hb : ∀ v, boundary u v = delta x v + delta y v) :
    dist x y ≤ edgeMass u :=
  edgeMass_ge_dist_aux (activeEdges u).card u x y hb le_rfl

omit [PseudoMetricSpace V] in
theorem boundary_add (u v : Cube V) (x : V) :
    boundary (u+v) x = boundary u x + boundary v x := by
  unfold boundary
  simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]

theorem edgeMass_add_eq_weightedDist (u v : Cube V) :
    edgeMass (u+v) = weightedDist u v := by
  classical
  unfold edgeMass activeEdges weightedDist
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro e _
  change (if u e+v e ≠ 0 then edgeWeight e else 0) =
    (if u e=v e then 0 else edgeWeight e)
  rcases bit_cases (u e) with hu|hu <;> rcases bit_cases (v e) with hv|hv <;>
    simp [hu,hv,double_zero]

/-- Exact cross-fiber distance separation on the weighted cube. -/
theorem fiber_separation (o x y : V) (u : Fiber o x) (v : Fiber o y) :
    dist x y ≤ weightedDist u.val v.val := by
  have hb : ∀ z, boundary (u.val+v.val) z = delta x z+delta y z := by
    intro z
    rw [boundary_add,u.property,v.property]
    calc
      delta o z+delta x z+(delta o z+delta y z) =
          (delta o z+delta o z)+(delta x z+delta y z) := by ring
      _ = _ := by rw [double_zero,zero_add]
  rw [← edgeMass_add_eq_weightedDist]
  exact edgeMass_ge_dist (u.val+v.val) x y hb

end FarmerJohnson.ParityFibers

#print axioms FarmerJohnson.ParityFibers.mem_activeEdges
#print axioms FarmerJohnson.ParityFibers.active_toggle_erase
#print axioms FarmerJohnson.ParityFibers.edgeMass_nonneg
#print axioms FarmerJohnson.ParityFibers.edgeMass_toggle
#print axioms FarmerJohnson.ParityFibers.incident_active_edge
#print axioms FarmerJohnson.ParityFibers.edgeMass_ge_dist_aux
#print axioms FarmerJohnson.ParityFibers.edgeMass_ge_dist
#print axioms FarmerJohnson.ParityFibers.boundary_add
#print axioms FarmerJohnson.ParityFibers.edgeMass_add_eq_weightedDist
#print axioms FarmerJohnson.ParityFibers.fiber_separation
