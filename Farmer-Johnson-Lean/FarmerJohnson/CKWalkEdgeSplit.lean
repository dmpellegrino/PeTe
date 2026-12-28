import Mathlib.Combinatorics.SimpleGraph.Path

/-! Splitting walks at a specified edge, including cycle detours with
exact length and no repeated occurrence of the removed edge. -/
namespace FarmerJohnson.CK
noncomputable section
variable {V : Type*} {G : SimpleGraph V}

theorem walk_split_edge {u v : V} (p : G.Walk u v) (e : Sym2 V) (he : e ∈ p.edges) :
    ∃ (x y : V) (h : G.Adj x y) (l : G.Walk u x) (r : G.Walk y v),
      s(x,y) = e ∧ p = l.append (.cons h r) := by
  induction p with
  | nil => simp at he
  | @cons a b c h p ih =>
    rcases List.mem_cons.mp he with he|he
    · exact ⟨a,b,h,.nil,p,he.symm,rfl⟩
    · obtain ⟨x,y,hy,l,r,hey,hp⟩ := ih he
      exact ⟨x,y,hy,.cons h l,r,hey,by rw [hp]; rfl⟩

theorem walk_split_no_repeat {u v : V} (p : G.Walk u v) (hp : p.IsTrail)
    (e : Sym2 V) (he : e ∈ p.edges) :
    ∃ (x y : V) (h : G.Adj x y) (l : G.Walk u x) (r : G.Walk y v),
      s(x,y) = e ∧ p = l.append (.cons h r) ∧
      e ∉ l.edges ∧ e ∉ r.edges ∧ l.length + 1 + r.length = p.length := by
  obtain ⟨x,y,h,l,r,he',rfl⟩ := walk_split_edge p e he
  have hnodup := hp.edges_nodup
  rw [SimpleGraph.Walk.edges_append,SimpleGraph.Walk.edges_cons] at hnodup
  have hnd := List.nodup_append.mp hnodup
  have hnl := hnd.2.2
  have hnr := (List.nodup_cons.mp hnd.2.1).1
  refine ⟨x,y,h,l,r,he',rfl,?_,?_,?_⟩
  · rw [←he']
    exact fun hh => List.disjoint_left.mp hnl hh (List.mem_cons_self)
  · rwa [←he']
  · simp [SimpleGraph.Walk.length_append,SimpleGraph.Walk.length_cons]
    omega

theorem cycle_detour {v u w : V} (p : G.Walk v v) (hp : p.IsCycle) (he : s(u,w) ∈ p.edges) :
    ∃ q : G.Walk u w, q.IsTrail ∧ s(u,w) ∉ q.edges ∧ q.length+1=p.length := by
  obtain ⟨x,y,h,l,r,hxy,hp',hl,hr,hlen⟩ := walk_split_no_repeat p hp.isTrail s(u,w) he
  have htrail : (r.append l).IsTrail := by
    have hh := hp.isTrail.edges_nodup
    rw [hp',SimpleGraph.Walk.edges_append,SimpleGraph.Walk.edges_cons] at hh
    have hn := List.nodup_append.mp hh
    rw [SimpleGraph.Walk.isTrail_def]
    rw [SimpleGraph.Walk.edges_append]
    exact List.Nodup.append (List.nodup_cons.mp hn.2.1).2 hn.1
      (List.disjoint_left.mpr fun e er el => List.disjoint_left.mp hn.2.2 el (List.mem_cons_of_mem _ er))
  have havoid : s(u,w) ∉ (r.append l).edges := by
    simp [SimpleGraph.Walk.edges_append,hl,hr]
  have hlen' : (r.append l).length+1=p.length := by
    simp [SimpleGraph.Walk.length_append]; omega
  rcases Sym2.eq_iff.mp hxy with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ⟨(r.append l).reverse,htrail.reverse,by simpa only [SimpleGraph.Walk.edges_reverse,List.mem_reverse] using havoid,by simpa only [SimpleGraph.Walk.length_reverse] using hlen'⟩
  · exact ⟨r.append l,htrail,havoid,hlen'⟩

end
end FarmerJohnson.CK
#print axioms FarmerJohnson.CK.walk_split_edge
#print axioms FarmerJohnson.CK.walk_split_no_repeat
#print axioms FarmerJohnson.CK.cycle_detour
