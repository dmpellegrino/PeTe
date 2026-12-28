import FarmerJohnson.CKShortestPath
import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-! A bounded collection of short routes is contained in a forest whenever
the combinatorial girth exceeds the total number of its edges. -/
namespace FarmerJohnson.CK
noncomputable section
open scoped ENat
variable {V : Type*} {G : SimpleGraph V}

theorem fromEdgeSet_le_of_subset (s : Finset (Sym2 V)) (hs : (s:Set (Sym2 V)) ⊆ G.edgeSet) :
    SimpleGraph.fromEdgeSet (s:Set (Sym2 V)) ≤ G := by
  rw [← SimpleGraph.fromEdgeSet_edgeSet (G:=G)]
  exact SimpleGraph.fromEdgeSet_mono hs

theorem smallEdgeSubgraph_isAcyclic (s : Finset (Sym2 V)) (hs : (s:Set (Sym2 V)) ⊆ G.edgeSet)
    (hg : (s.card:ℕ∞) < G.egirth) :
    (SimpleGraph.fromEdgeSet (s:Set (Sym2 V))).IsAcyclic := by
  classical
  intro v p hp
  let H := SimpleGraph.fromEdgeSet (s:Set (Sym2 V))
  have hHG : H ≤ G := fromEdgeSet_le_of_subset s hs
  have hpG := hp.mapLe hHG
  have hlen : (s.card:ℕ∞) < (p.length:ℕ∞) :=
    hg.trans_le (by simpa using (SimpleGraph.le_egirth.mp (le_refl G.egirth) v (p.mapLe hHG) hpG))
  have hcard : p.edges.toFinset.card ≤ s.card := by
    apply Finset.card_le_card
    intro e he
    have hh := p.edges_subset_edgeSet (List.mem_toFinset.mp he)
    rw [SimpleGraph.edgeSet_fromEdgeSet] at hh
    exact hh.1
  have hlen' : p.length ≤ s.card := by
    simpa [List.toFinset_card_of_nodup hp.isTrail.edges_nodup, SimpleGraph.Walk.length_edges] using hcard
  exact (not_lt_of_ge (show (p.length:ℕ∞) ≤ (s.card:ℕ∞) by exact_mod_cast hlen')) hlen

variable {I : Type*} [Fintype I] (u v : I → V) (p : ∀ i, G.Walk (u i) (v i))

def walkUnionEdges : Finset (Sym2 V) := by
  classical
  exact Finset.univ.biUnion (fun i => (p i).edges.toFinset)

theorem walkUnionEdges_contains (i : I) : ∀ e ∈ (p i).edges, e ∈ walkUnionEdges u v p := by
  classical
  intro e he
  exact Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,List.mem_toFinset.mpr he⟩

theorem walkUnionEdges_subset : (walkUnionEdges u v p : Set (Sym2 V)) ⊆ G.edgeSet := by
  classical
  intro e he
  obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp he
  exact (p i).edges_subset_edgeSet (List.mem_toFinset.mp hi)

theorem walkUnionEdges_card_le : (walkUnionEdges u v p).card ≤ ∑ i, (p i).length := by
  classical
  calc
    _ ≤ ∑ i, (p i).edges.toFinset.card := Finset.card_biUnion_le
    _ ≤ _ := Finset.sum_le_sum fun i _ => by
      simpa only [SimpleGraph.Walk.length_edges] using List.toFinset_card_le ((p i).edges)

theorem shortWalkUnion_acyclic (hg : ((∑ i, (p i).length:ℕ):ℕ∞) < G.egirth) :
    (SimpleGraph.fromEdgeSet (walkUnionEdges u v p : Set (Sym2 V))).IsAcyclic := by
  apply smallEdgeSubgraph_isAcyclic _ (walkUnionEdges_subset u v p)
  exact lt_of_le_of_lt (by exact_mod_cast walkUnionEdges_card_le u v p) hg

end
end FarmerJohnson.CK
#print axioms FarmerJohnson.CK.fromEdgeSet_le_of_subset
#print axioms FarmerJohnson.CK.smallEdgeSubgraph_isAcyclic
#print axioms FarmerJohnson.CK.walkUnionEdges_contains
#print axioms FarmerJohnson.CK.walkUnionEdges_subset
#print axioms FarmerJohnson.CK.walkUnionEdges_card_le
#print axioms FarmerJohnson.CK.shortWalkUnion_acyclic
