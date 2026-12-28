import FarmerJohnson.CKForestFourPoint

/-! Forest four-point on one component, without global connectedness. -/
namespace FarmerJohnson.CK
noncomputable section
variable {V : Type*} {G : SimpleGraph V} [DecidableEq V]
variable (w : V → V → ℝ) (m : ℝ) (hm : 0 < m)
    (hw : ∀ a b, G.Adj a b → m ≤ w a b) (hs : ∀ a b, w a b = w b a)
include hm hw

theorem forest_path_weight_le_walk (hG : G.IsAcyclic) {x y : V}
    (p q : G.Walk x y) (hp : p.IsPath) : walkWeight w p ≤ walkWeight w q := by
  have heq : p = q.bypass := congrArg Subtype.val
    (hG.path_unique ⟨p,hp⟩ ⟨q.bypass,q.bypass_isPath⟩)
  rw [heq]
  exact walkWeight_bypass_le w m hm hw q

include hs
theorem forest_paths_fourPoint (hG : G.IsAcyclic) {o x y z : V}
    (p : G.Walk o x) (q : G.Walk o y) (r : G.Walk o z)
    (xy : G.Walk x y) (yz : G.Walk y z) (xz : G.Walk x z)
    (hp : p.IsPath) (hq : q.IsPath) (hr : r.IsPath)
    (hxy : xy.IsPath) (hyz : yz.IsPath) (hxz : xz.IsPath) :
    walkWeight w q + walkWeight w xz ≤
      max (walkWeight w p + walkWeight w yz) (walkWeight w r + walkWeight w xy) := by
  obtain ⟨u,s,p',q',h1,h2,h3⟩ := forest_branch_paths hG p q hp hq
  obtain ⟨v,t,q'',r',h4,h5,h6⟩ := forest_branch_paths hG q r hq hr
  have heq1 : xy = p'.reverse.append q' :=
    congrArg Subtype.val (hG.path_unique ⟨xy,hxy⟩ ⟨_,h3⟩)
  have heq2 : yz = q''.reverse.append r' :=
    congrArg Subtype.val (hG.path_unique ⟨yz,hyz⟩ ⟨_,h6⟩)
  have H4 := congrArg (walkWeight w) heq1
  have H5 := congrArg (walkWeight w) heq2
  rw [walkWeight_append,walkWeight_reverse w hs] at H4 H5
  have H1' := congrArg (walkWeight w) h1
  have H2' := congrArg (walkWeight w) h2
  have H4' := congrArg (walkWeight w) h4
  have H5' := congrArg (walkWeight w) h5
  simp only [walkWeight_append] at H1' H2' H4' H5'
  rcases walk_prefix_compare s q' t q'' (h2.symm.trans h4) with ⟨j,hj⟩|⟨j,hj⟩
  · have h6' : r = s.append (j.append r') := by
      rw [h5,hj,SimpleGraph.Walk.append_assoc]
    have H6' := congrArg (walkWeight w) h6'
    simp only [walkWeight_append] at H6'
    have hb := forest_path_weight_le_walk w m hm hw hG xz (p'.reverse.append (j.append r')) hxz
    rw [walkWeight_append,walkWeight_reverse w hs,walkWeight_append] at hb
    exact le_max_of_le_right (by linarith)
  · have h6' : p = t.append (j.append p') := by
      rw [h1,hj,SimpleGraph.Walk.append_assoc]
    have H6' := congrArg (walkWeight w) h6'
    simp only [walkWeight_append] at H6'
    have hb := forest_path_weight_le_walk w m hm hw hG xz ((j.append p').reverse.append r') hxz
    rw [walkWeight_append,walkWeight_reverse w hs,walkWeight_append] at hb
    exact le_max_of_le_left (by linarith)

end
end FarmerJohnson.CK
#print axioms FarmerJohnson.CK.forest_path_weight_le_walk
#print axioms FarmerJohnson.CK.forest_paths_fourPoint
