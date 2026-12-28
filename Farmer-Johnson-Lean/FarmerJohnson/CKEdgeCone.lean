import FarmerJohnson.CKVertexLocalFourPoint

/-! In a sufficiently short forest, an adjacent pair lies on opposite
sides of the single edge, and every vertex is in an endpoint cone. -/
namespace FarmerJohnson.CK
noncomputable section
open scoped ENat BigOperators
variable {V : Type*} {G : SimpleGraph V} [DecidableEq V]
variable (w : V→V→ℝ) (hs : ∀ a b, w a b = w b a)
include hs

theorem forest_edge_cone (hG : G.IsAcyclic) {z u v : V} (he : G.Adj u v)
    (p : G.Walk z u) (q : G.Walk z v) (hp : p.IsPath) (hq : q.IsPath) :
    walkWeight w p = w u v + walkWeight w q ∨
      walkWeight w q = w u v + walkWeight w p := by
  obtain ⟨a,s,p',q',h1,h2,h3⟩ := forest_branch_paths hG p q hp hq
  have heq : p'.reverse.append q' = he.toWalk :=
    congrArg Subtype.val (hG.path_unique ⟨_,h3⟩ ⟨_,SimpleGraph.Walk.IsPath.of_adj he⟩)
  have hlen := congrArg SimpleGraph.Walk.length heq
  simp only [SimpleGraph.Walk.length_append,SimpleGraph.Walk.length_reverse,
    SimpleGraph.Adj.toWalk,SimpleGraph.Walk.length_cons,SimpleGraph.Walk.length_nil,zero_add] at hlen
  have H1 := congrArg (walkWeight w) h1
  have H2 := congrArg (walkWeight w) h2
  have H3 := congrArg (walkWeight w) heq
  simp only [walkWeight_append,walkWeight_reverse w hs,SimpleGraph.Adj.toWalk,walkWeight,add_zero] at H1 H2 H3
  by_cases h : p'.length = 0
  · have hp' : p'.Nil := SimpleGraph.Walk.nil_iff_length_eq.mpr h
    cases hp'
    simp only [walkWeight] at H1 H3
    right
    linarith
  · have hq' : q'.Nil := SimpleGraph.Walk.nil_iff_length_eq.mpr (by omega)
    cases hq'
    simp only [walkWeight] at H2 H3
    left
    linarith

theorem short_edge_cone {z u v : V} (he : G.Adj u v) (p : G.Walk z u) (q : G.Walk z v)
    (hp : p.IsPath) (hq : q.IsPath)
    (hg : ((p.length+q.length+1:ℕ):ℕ∞) < G.egirth) :
    walkWeight w p = w u v + walkWeight w q ∨
      walkWeight w q = w u v + walkWeight w p := by
  classical
  let U : Fin 3 → V := ![z,z,u]
  let W : Fin 3 → V := ![u,v,v]
  let P : (i : Fin 3) → G.Walk (U i) (W i) :=
    Fin.cases p (Fin.cases q (Fin.cases he.toWalk (fun i => i.elim0)))
  have hlen : (∑ i, (P i).length) = p.length+q.length+1 := by
    simp [Fin.sum_univ_succ,P,U,W,SimpleGraph.Adj.toWalk,add_assoc]
  have hG' := shortWalkUnion_acyclic U W P (by rw [hlen]; exact hg)
  let K := SimpleGraph.fromEdgeSet (walkUnionEdges U W P : Set (Sym2 V))
  have htr (i : Fin 3) : ∀ e, e ∈ (P i).edges → e ∈ K.edgeSet := by
    intro e he
    rw [SimpleGraph.edgeSet_fromEdgeSet]
    exact ⟨walkUnionEdges_contains U W P i e he,
      G.not_isDiag_of_mem_edgeSet ((P i).edges_subset_edgeSet he)⟩
  have heK : K.Adj u v := by
    change s(u,v) ∈ K.edgeSet
    apply htr 2
    change s(u,v) ∈ he.toWalk.edges
    simp [SimpleGraph.Adj.toWalk]
  let T (i : Fin 3) : K.Walk (U i) (W i) := (P i).transfer K (htr i)
  have htp : (T 0).IsPath := hp.transfer _
  have htq : (T 1).IsPath := hq.transfer _
  have H := forest_edge_cone w hs hG' heK (T 0) (T 1) htp htq
  change walkWeight w ((P 0).transfer K (htr 0)) = w u v + walkWeight w ((P 1).transfer K (htr 1)) ∨
    walkWeight w ((P 1).transfer K (htr 1)) = w u v + walkWeight w ((P 0).transfer K (htr 0)) at H
  simp only [walkWeight_transfer] at H
  exact H

variable [Fintype V] (m : ℝ) (hm : 0 < m)
    (hw : ∀ a b, G.Adj a b → m ≤ w a b) (hc : G.Preconnected)
include hm hw hc

theorem weightedDist_edge_cone (N : ℕ) (hg : (N:ℕ∞) ≤ G.egirth)
    {z u v : V} (he : G.Adj u v)
    (h : weightedDist (G:=G) w z u + weightedDist (G:=G) w z v + m < (N:ℝ)*m) :
    weightedDist (G:=G) w z u = w u v + weightedDist (G:=G) w z v ∨
      weightedDist (G:=G) w z v = w u v + weightedDist (G:=G) w z u := by
  obtain ⟨p,hp⟩ := exists_weightedDist_walk w m hm hw hc z u
  obtain ⟨q,hq⟩ := exists_weightedDist_walk w m hm hw hc z v
  have hlen : ((p.length+q.length+1:ℕ):ℝ)*m < (N:ℝ)*m := by
    push_cast
    linarith [walkWeight_lower w m hw p,walkWeight_lower w m hw q]
  have hnat : p.length+q.length+1 < N := by
    exact_mod_cast (lt_of_mul_lt_mul_right hlen hm.le)
  have hg' : ((p.length+q.length+1:ℕ):ℕ∞) < G.egirth :=
    lt_of_lt_of_le (by exact_mod_cast hnat) hg
  simpa only [hp,hq] using short_edge_cone w hs he p q
    (isPath_of_weightedDist_walk w m hm hw p hp)
    (isPath_of_weightedDist_walk w m hm hw q hq) hg'

theorem weightedDist_adj_eq (N : ℕ) (hg : (N:ℕ∞) ≤ G.egirth)
    {u v : V} (he : G.Adj u v) (h : w u v + m < (N:ℝ)*m) :
    weightedDist (G:=G) w u v = w u v := by
  have h' : weightedDist (G:=G) w u u + weightedDist (G:=G) w u v + m < (N:ℝ)*m := by
    rw [weightedDist_self w m hm hw hc]
    linarith [weightedDist_adj_le w m hm hw he]
  rcases weightedDist_edge_cone w hs m hm hw hc N hg he h' with H|H
  · rw [weightedDist_self w m hm hw hc] at H
    linarith [weightedDist_nonneg w m hm hw hc u v,hw u v he]
  · rw [weightedDist_self w m hm hw hc,add_zero] at H
    exact H

end
end FarmerJohnson.CK
#print axioms FarmerJohnson.CK.forest_edge_cone
#print axioms FarmerJohnson.CK.short_edge_cone
#print axioms FarmerJohnson.CK.weightedDist_edge_cone
#print axioms FarmerJohnson.CK.weightedDist_adj_eq
