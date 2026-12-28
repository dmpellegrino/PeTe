import FarmerJohnson.CKWalkEdgeSplit
import FarmerJohnson.CKSwitchAuxDetour
import Mathlib.Combinatorics.SimpleGraph.Girth

/-! Deterministic two-edge switching creates no short cycle when the
auxiliary edge is far away and has no short detour in the retained graph. -/
namespace FarmerJohnson.CK
noncomputable section
variable {V : Type*} {R H : SimpleGraph V}

theorem switch_no_first_short_cycle_strong {u v s t : V} (m : ℕ)
    (hH : ∀ e ∈ H.edgeSet, e ∈ R.edgeSet ∨ e = s(u,t) ∨ e = s(s,v))
    (hfar : ∀ x y, (x=u ∨ x=v) → (y=s ∨ y=t) →
      ∀ p : R.Walk x y, m ≤ p.length)
    (haux : ∀ p : R.Walk s t, m-1 ≤ p.length)
    {b : V} (c : H.Walk b b) (hc : c.IsCycle) (hlen : c.length ≤ m) :
    s(u,t) ∉ c.edges := by
  classical
  intro hmem
  obtain ⟨p,hp,havoid,hpL⟩ := cycle_detour c hc hmem
  by_cases hother : s(s,v) ∈ p.edges
  · obtain ⟨x,y,h,l,r,heq,hp',hl,hr,hLR⟩ :=
      walk_split_no_repeat p hp s(s,v) hother
    have hlR : ∀ e ∈ l.edges, e ∈ R.edgeSet := by
      intro e he
      have hm : e ∈ p.edges := by rw [hp',SimpleGraph.Walk.edges_append]; exact List.mem_append_left _ he
      rcases hH e (l.edges_subset_edgeSet he) with h|h|h
      · exact h
      · exact (havoid (h ▸ hm)).elim
      · exact (hl (h ▸ he)).elim
    have hrR : ∀ e ∈ r.edges, e ∈ R.edgeSet := by
      intro e he
      have hm : e ∈ p.edges := by
        rw [hp',SimpleGraph.Walk.edges_append,SimpleGraph.Walk.edges_cons]
        exact List.mem_append_right _ (List.mem_cons_of_mem _ he)
      rcases hH e (r.edges_subset_edgeSet he) with h|h|h
      · exact h
      · exact (havoid (h ▸ hm)).elim
      · exact (hr (h ▸ he)).elim
    rcases Sym2.eq_iff.mp heq with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · have h := hfar _ _ (Or.inl rfl) (Or.inl rfl) (l.transfer R hlR)
      rw [SimpleGraph.Walk.length_transfer] at h
      omega
    · have h := haux (r.transfer R hrR)
      rw [SimpleGraph.Walk.length_transfer] at h
      omega
  · have hR : ∀ e ∈ p.edges, e ∈ R.edgeSet := by
      intro e he
      rcases hH e (p.edges_subset_edgeSet he) with h|h|h
      · exact h
      · exact (havoid (h ▸ he)).elim
      · exact (hother (h ▸ he)).elim
    have h := hfar u t (Or.inl rfl) (Or.inr rfl) (p.transfer R hR)
    rw [SimpleGraph.Walk.length_transfer] at h
    omega

theorem switch_preserves_short_cycles_strong {u v s t : V} (m : ℕ)
    (hH : ∀ e ∈ H.edgeSet, e ∈ R.edgeSet ∨ e = s(u,t) ∨ e = s(s,v))
    (hfar : ∀ x y, (x=u ∨ x=v) → (y=s ∨ y=t) →
      ∀ p : R.Walk x y, m ≤ p.length)
    (haux : ∀ p : R.Walk s t, m-1 ≤ p.length)
    {b : V} (c : H.Walk b b) (hc : c.IsCycle) (hlen : c.length ≤ m) :
    ∀ e ∈ c.edges, e ∈ R.edgeSet := by
  have hn₁ := switch_no_first_short_cycle_strong m hH hfar haux c hc hlen
  have hH' : ∀ e ∈ H.edgeSet, e ∈ R.edgeSet ∨ e = s(v,s) ∨ e = s(t,u) := by
    intro e he
    rcases hH e he with h|h|h
    · exact Or.inl h
    · exact Or.inr (Or.inr (h.trans (Sym2.eq_swap)))
    · exact Or.inr (Or.inl (h.trans (Sym2.eq_swap)))
  have hfar' : ∀ x y, (x=v ∨ x=u) → (y=t ∨ y=s) →
      ∀ p : R.Walk x y, m ≤ p.length :=
    fun x y hx hy p => hfar x y hx.symm hy.symm p
  have haux' (p : R.Walk t s) : m-1 ≤ p.length := by
    simpa only [SimpleGraph.Walk.length_reverse] using haux p.reverse
  have hn₂ := switch_no_first_short_cycle_strong m hH' hfar' haux' c hc hlen
  intro e he
  rcases hH e (c.edges_subset_edgeSet he) with h|h|h
  · exact h
  · exact hn₁ (h ▸ he) |>.elim
  · exact hn₂ ((h.trans Sym2.eq_swap) ▸ he) |>.elim

open scoped ENat

theorem aux_detour_of_girth {G : SimpleGraph V} {s t : V}
    (m : ℕ) (hg : (m:ℕ∞) ≤ G.egirth)
    (he : G.Adj s t) (hRG : R ≤ G) (hremoved : s(s,t) ∉ R.edgeSet)
    (p : R.Walk s t) : m-1 ≤ p.length := by
  by_cases hm : m = 0
  · simp [hm]
  apply no_short_aux_detour (m-1) he hRG hremoved _ p
  intro z c hc hlen _
  have h := SimpleGraph.le_egirth.mp hg z c hc
  have hh : m ≤ c.length := by exact_mod_cast h
  omega

end
end FarmerJohnson.CK
#print axioms FarmerJohnson.CK.switch_no_first_short_cycle_strong
#print axioms FarmerJohnson.CK.switch_preserves_short_cycles_strong
#print axioms FarmerJohnson.CK.aux_detour_of_girth
