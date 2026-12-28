import FarmerJohnson.CKForestBranch

/-! Weighted tree vertex distance satisfies the four-point inequality. -/
namespace FarmerJohnson.CK
noncomputable section
variable {V : Type*} {G : SimpleGraph V}

/-- Two prefixes of one walk are nested. -/
theorem walk_prefix_compare {o x y z : V} (p : G.Walk o x) (p' : G.Walk x z)
    (q : G.Walk o y) (q' : G.Walk y z) (h : p.append p' = q.append q') :
    (∃ u : G.Walk x y, q = p.append u) ∨ (∃ u : G.Walk y x, p = q.append u) := by
  induction p generalizing y with
  | nil => exact Or.inl ⟨q,rfl⟩
  | @cons o a x ha p ih =>
    cases q with
    | nil => exact Or.inr ⟨.cons ha p,rfl⟩
    | @cons _ b y hb q =>
      simp only [SimpleGraph.Walk.append] at h
      have he : a = b := by
        have hh := congrArg SimpleGraph.Walk.support h
        simp only [SimpleGraph.Walk.support_cons] at hh
        have hh' := (List.cons.inj hh).2
        have h1 : (p.append p').support.head? = some a := by cases (p.append p') <;> rfl
        have h2 : (q.append q').support.head? = some b := by cases (q.append q') <;> rfl
        exact Option.some.inj (h1.symm.trans ((congrArg List.head? hh').trans h2))
      subst b
      have h' : p.append p' = q.append q' := by injection h
      rcases ih p' q q' h' with ⟨u,hu⟩|⟨u,hu⟩
      · exact Or.inl ⟨u,by simp [SimpleGraph.Walk.append,←hu]⟩
      · exact Or.inr ⟨u,by simp [SimpleGraph.Walk.append,←hu]⟩

variable [DecidableEq V]
variable (w : V → V → ℝ) (m : ℝ) (hm : 0 < m)
    (hw : ∀ a b, G.Adj a b → m ≤ w a b) (hs : ∀ a b, w a b = w b a)
variable [Fintype V]
include hm hw

theorem weightedDist_eq_path_weight (hc : G.Preconnected) (hG : G.IsAcyclic)
    {x y : V} (p : G.Walk x y) (hp : p.IsPath) :
    weightedDist (G:=G) w x y = walkWeight w p := by
  obtain ⟨q,hq⟩ := exists_weightedDist_walk w m hm hw hc x y
  have hqp : q.IsPath := isPath_of_weightedDist_walk w m hm hw q hq
  have h := hG.path_unique ⟨p,hp⟩ ⟨q,hqp⟩
  have heq : p = q := congrArg Subtype.val h
  rw [heq,hq]

include hs
theorem weightedDist_forest_fourPoint (hc : G.Preconnected) (hG : G.IsAcyclic) (o x y z : V) :
    weightedDist (G:=G) w o y + weightedDist (G:=G) w x z ≤
    max (weightedDist (G:=G) w o x + weightedDist (G:=G) w y z)
        (weightedDist (G:=G) w o z + weightedDist (G:=G) w x y) := by
  obtain ⟨px⟩ := hc o x
  obtain ⟨py⟩ := hc o y
  obtain ⟨pz⟩ := hc o z
  -- Replace arbitrary walks by their simple bypasses.
  let p := px.bypass
  let q := py.bypass
  let r := pz.bypass
  have hp := px.bypass_isPath
  have hq := py.bypass_isPath
  have hr := pz.bypass_isPath
  obtain ⟨u,s,p',q',h1,h2,h3⟩ := forest_branch_paths hG p q hp hq
  obtain ⟨v,t,q'',r',h4,h5,h6⟩ := forest_branch_paths hG q r hq hr
  have H1 := weightedDist_eq_path_weight w m hm hw hc hG p hp
  have H2 := weightedDist_eq_path_weight w m hm hw hc hG q hq
  have H3 := weightedDist_eq_path_weight w m hm hw hc hG r hr
  have H4 := weightedDist_eq_path_weight w m hm hw hc hG _ h3
  have H5 := weightedDist_eq_path_weight w m hm hw hc hG _ h6
  rw [walkWeight_append,walkWeight_reverse w hs] at H4 H5
  have H1' := congrArg (walkWeight w) h1
  have H2' := congrArg (walkWeight w) h2
  have H4' := congrArg (walkWeight w) h4
  have H5' := congrArg (walkWeight w) h5
  simp only [walkWeight_append] at H1' H2' H4' H5'
  rcases walk_prefix_compare s q' t q'' (h2.symm.trans h4) with ⟨j,hj⟩|⟨j,hj⟩
  · -- s is the shorter common prefix, also a prefix of r.
    have h6' : r = s.append (j.append r') := by
      rw [h5,hj,SimpleGraph.Walk.append_assoc]
    have H6' := congrArg (walkWeight w) h6'
    simp only [walkWeight_append] at H6'
    have hb := weightedDist_le_weight w m hm hw (p'.reverse.append (j.append r'))
    rw [walkWeight_append,walkWeight_reverse w hs,walkWeight_append] at hb
    exact le_max_of_le_right (by linarith)
  · -- t is the shorter common prefix, also a prefix of p.
    have h6' : p = t.append (j.append p') := by
      rw [h1,hj,SimpleGraph.Walk.append_assoc]
    have H6' := congrArg (walkWeight w) h6'
    simp only [walkWeight_append] at H6'
    have hb := weightedDist_le_weight w m hm hw ((j.append p').reverse.append r')
    rw [walkWeight_append,walkWeight_reverse w hs,walkWeight_append] at hb
    exact le_max_of_le_left (by linarith)

end
end FarmerJohnson.CK
#print axioms FarmerJohnson.CK.walk_prefix_compare
#print axioms FarmerJohnson.CK.weightedDist_eq_path_weight
#print axioms FarmerJohnson.CK.weightedDist_forest_fourPoint
