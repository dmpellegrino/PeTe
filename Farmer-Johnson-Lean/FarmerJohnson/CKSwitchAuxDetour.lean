import FarmerJohnson.CKSwitchNoNewCycle

/-! An old edge not on any short cycle cannot have a short detour
after deletion. -/
namespace FarmerJohnson.CK
noncomputable section
variable {V : Type*} {G R : SimpleGraph V}

theorem no_short_aux_detour {s t : V} (m : ℕ) (he : G.Adj s t)
    (hRG : R ≤ G) (hremoved : s(s,t) ∉ R.edgeSet)
    (hgood : ∀ (z : V) (c : G.Walk z z), c.IsCycle → c.length ≤ m → s(s,t) ∉ c.edges)
    (p : R.Walk s t) : m ≤ p.length := by
  classical
  by_contra! hn
  let q := p.bypass
  have hq : q.IsPath := p.bypass_isPath
  have hql : q.length ≤ p.length := p.length_bypass_le
  have ht : ∀ e ∈ q.edges, e ∈ G.edgeSet := fun e he => SimpleGraph.edgeSet_mono hRG (q.edges_subset_edgeSet he)
  let qG := q.transfer G ht
  have hqG : qG.IsPath := hq.transfer ht
  have havoid : s(t,s) ∉ qG.edges := by
    change s(t,s) ∉ (q.transfer G ht).edges
    rw [SimpleGraph.Walk.edges_transfer,Sym2.eq_swap]
    intro h
    exact hremoved (q.edges_subset_edgeSet h)
  let c : G.Walk t t := .cons (G.symm he) qG
  have hc : c.IsCycle := SimpleGraph.Path.cons_isCycle ⟨qG,hqG⟩ (G.symm he) havoid
  have hcl : c.length ≤ m := by
    change qG.length+1 ≤ m
    change (q.transfer G ht).length+1 ≤ m
    rw [SimpleGraph.Walk.length_transfer]
    omega
  apply hgood t c hc hcl
  change s(s,t) ∈ s(t,s) :: qG.edges
  exact List.mem_cons.mpr (Or.inl Sym2.eq_swap)

end
end FarmerJohnson.CK
#print axioms FarmerJohnson.CK.no_short_aux_detour
