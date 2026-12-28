import FarmerJohnson.CKForestPathFourPoint

/-! Six short simple paths in a large-girth graph obey four-point. -/
namespace FarmerJohnson.CK
noncomputable section
open scoped ENat BigOperators
variable {V : Type*} {G H : SimpleGraph V}

theorem walkWeight_transfer (w : V → V → ℝ) {u v : V}
    (p : G.Walk u v) (hp : ∀ e, e ∈ p.edges → e ∈ H.edgeSet) :
    walkWeight w (p.transfer H hp) = walkWeight w p := by
  induction p with
  | nil => rfl
  | cons h p ih => simp only [SimpleGraph.Walk.transfer,walkWeight,ih]

variable [DecidableEq V] (w : V → V → ℝ) (m : ℝ) (hm : 0 < m)
    (hw : ∀ a b, G.Adj a b → m ≤ w a b) (hs : ∀ a b, w a b = w b a)
include hm hw hs

theorem short_paths_fourPoint {o x y z : V}
    (p : G.Walk o x) (q : G.Walk o y) (r : G.Walk o z)
    (xy : G.Walk x y) (yz : G.Walk y z) (xz : G.Walk x z)
    (hp : p.IsPath) (hq : q.IsPath) (hr : r.IsPath)
    (hxy : xy.IsPath) (hyz : yz.IsPath) (hxz : xz.IsPath)
    (hg : ((p.length+q.length+r.length+xy.length+yz.length+xz.length:ℕ):ℕ∞) < G.egirth) :
    walkWeight w q + walkWeight w xz ≤
      max (walkWeight w p + walkWeight w yz) (walkWeight w r + walkWeight w xy) := by
  classical
  let U : Fin 6 → V := ![o,o,o,x,y,x]
  let W : Fin 6 → V := ![x,y,z,y,z,z]
  let P : (i : Fin 6) → G.Walk (U i) (W i) :=
    Fin.cases p (Fin.cases q (Fin.cases r (Fin.cases xy (Fin.cases yz (Fin.cases xz (fun i => i.elim0))))))
  have hlen : (∑ i, (P i).length) = p.length+q.length+r.length+xy.length+yz.length+xz.length := by
    simp [Fin.sum_univ_succ,P,U,W]
    omega
  have hG' := shortWalkUnion_acyclic U W P (by rw [hlen]; exact hg)
  let K := SimpleGraph.fromEdgeSet (walkUnionEdges U W P : Set (Sym2 V))
  have hKG : K ≤ G := fromEdgeSet_le_of_subset _ (walkUnionEdges_subset U W P)
  have htr (i : Fin 6) : ∀ e, e ∈ (P i).edges → e ∈ K.edgeSet := by
    intro e he
    rw [SimpleGraph.edgeSet_fromEdgeSet]
    exact ⟨walkUnionEdges_contains U W P i e he,
      G.not_isDiag_of_mem_edgeSet ((P i).edges_subset_edgeSet he)⟩
  let T (i : Fin 6) : K.Walk (U i) (W i) := (P i).transfer K (htr i)
  have htp : (T 0).IsPath := hp.transfer _
  have htq : (T 1).IsPath := hq.transfer _
  have htr' : (T 2).IsPath := hr.transfer _
  have htxy : (T 3).IsPath := hxy.transfer _
  have htyz : (T 4).IsPath := hyz.transfer _
  have htxz : (T 5).IsPath := hxz.transfer _
  have h := forest_paths_fourPoint w m hm (fun a b hab => hw a b (hKG hab)) hs hG'
    (T 0) (T 1) (T 2) (T 3) (T 4) (T 5) htp htq htr' htxy htyz htxz
  simp only [T,walkWeight_transfer] at h
  exact h

end
end FarmerJohnson.CK
#print axioms FarmerJohnson.CK.walkWeight_transfer
#print axioms FarmerJohnson.CK.short_paths_fourPoint
