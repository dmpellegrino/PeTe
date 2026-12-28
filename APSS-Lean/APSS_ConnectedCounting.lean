module
public import Mathlib.Data.List.Chain
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Tauto
public section
open scoped BigOperators
namespace APSS
variable {V : Type*} [DecidableEq V]

/-- Connectedness of a finite vertex set in a graph given by its neighbor lists. -/
@[expose] def CutConnected (N : V → Finset V) (S : Finset V) : Prop :=
  ∀ T : Finset V, T.Nonempty → T ⊂ S →
    ∃ a ∈ T, ∃ b ∈ S, b ∉ T ∧ b ∈ N a

/-- The usual formulation using finite chains in the vertex set. -/
@[expose] def ChainConnected (N : V → Finset V) (S : Finset V) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, ∃ l : List V,
    l.head? = some a ∧ b ∈ l ∧ (∀ c ∈ l, c ∈ S) ∧
    l.IsChain (fun x y => y ∈ N x)

omit [DecidableEq V] in
theorem chain_stays_in (N : V → Finset V) (S T : Finset V)
    (hclosed : ∀ a ∈ T, ∀ b ∈ S, b ∈ N a → b ∈ T)
    (l : List V) (hc : l.IsChain (fun x y => y ∈ N x))
    (hs : ∀ x ∈ l, x ∈ S) (a : V) (ha : l.head? = some a) (hat : a ∈ T) :
    ∀ x ∈ l, x ∈ T := by
  induction l generalizing a with
  | nil => simp at ha
  | cons d l ih =>
    have hda : d = a := by simpa using ha
    subst a
    cases l with
    | nil => simpa using hat
    | cons e l =>
      have hce := List.isChain_cons_cons.mp hc
      have het := hclosed d hat e (hs e (by simp)) hce.1
      have H := ih hce.2 (fun x hx => hs x (by simp [hx])) e rfl het
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hat
      · exact H x hx

theorem chainConnected_cutConnected (N : V → Finset V) (S : Finset V)
    (hS : ChainConnected N S) : CutConnected N S := by
  intro T hT ht
  by_contra! h
  obtain ⟨a,ha⟩ := hT
  have hsub : T ⊆ S := ht.subset
  obtain ⟨b,hbs,hsuberase⟩ := Finset.ssubset_iff_exists_subset_erase.mp ht
  have hbt : b ∉ T := fun hb => (Finset.notMem_erase b S) (hsuberase hb)
  obtain ⟨l,hhead,hb,hls,hc⟩ := hS a (hsub ha) b hbs
  have hclosed (a : V) (ha : a ∈ T) (b : V) (hb : b ∈ S) (hn : b ∈ N a) :
      b ∈ T := by
    by_contra hb'
    exact h a ha b hb hb' hn
  exact hbt (chain_stays_in N S T hclosed l hc hls a hhead ha b hb)

/-- Inserting one round trip to a new neighbor preserves the chain. -/
theorem chain_insert_roundtrip (N : V → Finset V) {a b : V}
    (hab : b ∈ N a) (hba : a ∈ N b) (l : List V)
    (hc : l.IsChain (fun x y => y ∈ N x)) (ha : a ∈ l) :
    ∃ l' : List V, l'.IsChain (fun x y => y ∈ N x) ∧
      l'.toFinset = insert b l.toFinset ∧ l'.length = l.length+2 := by
  obtain ⟨l₁,l₂,rfl⟩ := List.append_of_mem ha
  refine ⟨l₁ ++ a :: b :: a :: l₂, ?_, ?_, by simp; omega⟩
  · have H := List.isChain_split.mp hc
    exact List.isChain_append_cons_cons.mpr ⟨H.1,hab,
      List.isChain_cons_cons.mpr ⟨hba,H.2⟩⟩
  · ext x
    simp only [List.mem_toFinset, List.mem_append, List.mem_cons, Finset.mem_insert]
    tauto

/-- A connected h-vertex set is the range of a chain of 2(h-1) steps.
This depth-first tour bound has no dependence on the ambient size. -/
theorem connected_exists_short_chain (N : V → Finset V) (S : Finset V)
    (hsym : ∀ a b, b ∈ N a → a ∈ N b)
    (hS : S.Nonempty) (hc : CutConnected N S) :
    ∃ l : List V, l.IsChain (fun x y => y ∈ N x) ∧
      l.toFinset = S ∧ l.length = 2*S.card-1 := by
  have H (k : ℕ) (hk : k+1 ≤ S.card) :
      ∃ l : List V, l.IsChain (fun x y => y ∈ N x) ∧ l.toFinset ⊆ S ∧
        l.toFinset.card = k+1 ∧ l.length = 2*k+1 := by
    induction k with
    | zero =>
      obtain ⟨a,ha⟩ := hS
      exact ⟨[a], by simp, by simpa, by simp, by simp⟩
    | succ k ih =>
      obtain ⟨l,hl,hsub,hcard,hlen⟩ := ih (by omega)
      have hlt : l.toFinset ⊂ S := Finset.ssubset_iff_subset_ne.mpr
        ⟨hsub, fun he => by rw [he] at hcard; omega⟩
      have hne : l.toFinset.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨a,ha,b,hbs,hbt,hab⟩ := hc l.toFinset hne hlt
      obtain ⟨l',hl',he,hlen'⟩ := chain_insert_roundtrip N hab (hsym a b hab) l hl
        (List.mem_toFinset.mp ha)
      refine ⟨l',hl',?_,?_,by omega⟩
      · rw [he]; exact Finset.insert_subset hbs hsub
      · rw [he,Finset.card_insert_of_notMem hbt]; omega
  obtain ⟨l,hl,hsub,hcard,hlen⟩ := H (S.card-1) (by have := Finset.card_pos.mpr hS; omega)
  have hc' : 0 < S.card := Finset.card_pos.mpr hS
  exact ⟨l,hl,Finset.eq_of_subset_of_card_le hsub (by omega),by omega⟩

/-- Enumerate chains with exactly k steps starting at a fixed vertex. -/
def walkCodes (N : V → Finset V) : ℕ → V → Finset (List V)
  | 0, a => {[a]}
  | k+1, a => (N a).biUnion (fun b => (walkCodes N k b).image (List.cons a))

theorem chain_mem_walkCodes (N : V → Finset V) (k : ℕ) (a : V) (l : List V)
    (hl : (a :: l).IsChain (fun x y => y ∈ N x)) (hlen : l.length = k) :
    a :: l ∈ walkCodes N k a := by
  induction k generalizing a l with
  | zero =>
    have he : l = [] := List.length_eq_zero_iff.mp hlen
    simp [he,walkCodes]
  | succ k ih =>
    cases l with
    | nil => simp at hlen
    | cons b l =>
      have h := List.isChain_cons_cons.mp hl
      have hmem := ih b l h.2 (by simpa using hlen)
      rw [walkCodes]
      exact Finset.mem_biUnion.mpr ⟨b,h.1,Finset.mem_image.mpr ⟨b::l,hmem,rfl⟩⟩

theorem walkCodes_card_le (N : V → Finset V) (D : ℕ)
    (hD : ∀ a, (N a).card ≤ D) (k : ℕ) (a : V) :
    (walkCodes N k a).card ≤ D^k := by
  induction k generalizing a with
  | zero => simp [walkCodes]
  | succ k ih =>
    rw [walkCodes]
    calc
      _ ≤ (N a).card * D^k :=
        Finset.card_biUnion_le_card_mul _ _ _ (fun b _ => Finset.card_image_le.trans (ih b))
      _ ≤ D^(k+1) := by rw [pow_succ']; gcongr; exact hD a

/-- All connected sets of cardinal h, represented as a finite family. -/
@[expose] noncomputable def connectedSets [Fintype V] (N : V → Finset V) (h : ℕ) :
    Finset (Finset V) := by
  classical exact (Finset.univ.powersetCard h).filter (CutConnected N)

theorem card_connectedSets_le [Fintype V] (N : V → Finset V) (D h : ℕ)
    (hsym : ∀ a b, b ∈ N a → a ∈ N b) (hD : ∀ a, (N a).card ≤ D) (hh : 0 < h) :
    (connectedSets N h).card ≤ Fintype.card V * D^(2*(h-1)) := by
  classical
  let W := Finset.univ.biUnion (fun a : V => walkCodes N (2*(h-1)) a)
  have hsub : connectedSets N h ⊆ W.image List.toFinset := by
    intro S hS
    unfold connectedSets at hS
    obtain ⟨hm,hconn⟩ := Finset.mem_filter.mp hS
    have hcard := (Finset.mem_powersetCard.mp hm).2
    have hne : S.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨l,hl,he,hlen⟩ := connected_exists_short_chain N S hsym hne hconn
    cases l with
    | nil => simp at hlen; omega
    | cons a l =>
      have hmem := chain_mem_walkCodes N (2*(h-1)) a l hl (by simp at hlen; omega)
      exact Finset.mem_image.mpr ⟨a::l,Finset.mem_biUnion.mpr ⟨a,Finset.mem_univ _,hmem⟩,he⟩
  exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by
    unfold W
    simpa using Finset.card_biUnion_le_card_mul Finset.univ _ (D^(2*(h-1)))
      (fun a _ => walkCodes_card_le N D hD _ a)))

#print axioms chain_stays_in
#print axioms chainConnected_cutConnected
#print axioms chain_insert_roundtrip
#print axioms connected_exists_short_chain
#print axioms chain_mem_walkCodes
#print axioms walkCodes_card_le
#print axioms card_connectedSets_le
end APSS
