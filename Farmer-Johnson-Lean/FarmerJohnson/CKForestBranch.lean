import FarmerJohnson.CKSmallForest

/-! Rooted paths in a forest cannot diverge and meet again. -/
namespace FarmerJohnson.CK
noncomputable section
variable {V : Type*} {G : SimpleGraph V} [DecidableEq V]

theorem forest_prefix_unique (hG : G.IsAcyclic) {o x y z : V}
    (p : G.Walk o x) (q : G.Walk o y) (hp : p.IsPath) (hq : q.IsPath)
    (hzp : z ∈ p.support) (hzq : z ∈ q.support) :
    p.takeUntil z hzp = q.takeUntil z hzq := by
  have h := hG.path_unique ⟨p.takeUntil z hzp,hp.takeUntil hzp⟩
    ⟨q.takeUntil z hzq,hq.takeUntil hzq⟩
  exact congrArg Subtype.val h

theorem forest_distinct_heads_no_common (hG : G.IsAcyclic) {o u v x y : V}
    (hu : G.Adj o u) (hv : G.Adj o v) (p : G.Walk u x) (q : G.Walk v y)
    (hp : (p.cons hu).IsPath) (hq : (q.cons hv).IsPath) (hn : u ≠ v) :
    ∀ z, z ∈ p.support → z ∉ q.support := by
  intro z hz hz'
  have hzo : o ≠ z := by
    intro h
    subst z
    exact (SimpleGraph.Walk.cons_isPath_iff hu p).mp hp |>.2 hz
  have ha : z ∈ (p.cons hu).support := by simp [hz]
  have hb : z ∈ (q.cons hv).support := by simp [hz']
  have h := forest_prefix_unique hG (p.cons hu) (q.cons hv) hp hq ha hb
  rw [SimpleGraph.Walk.takeUntil_cons hz hzo hu,SimpleGraph.Walk.takeUntil_cons hz' hzo hv] at h
  have hs := congrArg SimpleGraph.Walk.support h
  simp only [SimpleGraph.Walk.support_cons] at hs
  have hs' := List.cons.inj hs |>.2
  have h1 : (p.takeUntil z hz).support.head? = some u := by
    cases (p.takeUntil z hz) <;> rfl
  have h2 : (q.takeUntil z hz').support.head? = some v := by
    cases (q.takeUntil z hz') <;> rfl
  exact hn (Option.some.inj (h1.symm.trans ((congrArg List.head? hs').trans h2)))

theorem forest_head_diverge_path (hG : G.IsAcyclic) {o u v x y : V}
    (hu : G.Adj o u) (hv : G.Adj o v) (p : G.Walk u x) (q : G.Walk v y)
    (hp : (p.cons hu).IsPath) (hq : (q.cons hv).IsPath) (hn : u ≠ v) :
    ((p.cons hu).reverse.append (q.cons hv)).IsPath := by
  apply SimpleGraph.Walk.IsPath.mk'
  rw [SimpleGraph.Walk.support_append]
  simp only [SimpleGraph.Walk.support_cons,List.tail_cons]
  apply List.Nodup.append
  · exact hp.reverse.support_nodup
  · exact (SimpleGraph.Walk.cons_isPath_iff hv q).mp hq |>.1.support_nodup
  · apply List.disjoint_left.mpr
    intro z hz
    rw [SimpleGraph.Walk.support_reverse,List.mem_reverse,SimpleGraph.Walk.support_cons,List.mem_cons] at hz
    rcases hz with rfl | hz
    · exact (SimpleGraph.Walk.cons_isPath_iff hv q).mp hq |>.2
    · exact forest_distinct_heads_no_common hG hu hv p q hp hq hn z hz

theorem forest_branch_paths (hG : G.IsAcyclic) {o x y : V}
    (p : G.Walk o x) (q : G.Walk o y) (hp : p.IsPath) (hq : q.IsPath) :
    ∃ (z : V) (s : G.Walk o z) (p' : G.Walk z x) (q' : G.Walk z y),
      p = s.append p' ∧ q = s.append q' ∧ (p'.reverse.append q').IsPath := by
  induction p generalizing y with
  | nil =>
    refine ⟨_,.nil,.nil,q,rfl,rfl,?_⟩
    simpa using hq
  | @cons o u x hu p ih =>
    cases q with
    | nil =>
      refine ⟨o,.nil,.cons hu p,.nil,rfl,rfl,?_⟩
      simpa using hp.reverse
    | @cons _ v y hv q =>
      by_cases huv : u = v
      · subst v
        obtain ⟨z,s,p',q',h1,h2,h3⟩ := ih q hp.of_cons hq.of_cons
        refine ⟨z,.cons hu s,p',q',?_,?_,h3⟩
        · simp only [SimpleGraph.Walk.append]; rw [←h1]
        · simp only [SimpleGraph.Walk.append]; rw [←h2]
      · exact ⟨o,.nil, .cons hu p, .cons hv q,rfl,rfl,
          forest_head_diverge_path hG hu hv p q hp hq huv⟩

end
end FarmerJohnson.CK
#print axioms FarmerJohnson.CK.forest_prefix_unique
#print axioms FarmerJohnson.CK.forest_distinct_heads_no_common
#print axioms FarmerJohnson.CK.forest_head_diverge_path
#print axioms FarmerJohnson.CK.forest_branch_paths
