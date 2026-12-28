import FarmerJohnson.CKSwitchNoNewCycle
import Mathlib.Combinatorics.SimpleGraph.Connectivity.WalkCounting

/-! Finite count of rooted oriented short cycles, and strict decrease
when every new short cycle is retained and at least one old one is lost. -/
namespace FarmerJohnson.CK
noncomputable section
variable {V : Type*} {G H : SimpleGraph V}

def ShortCycle (G : SimpleGraph V) (m : ℕ) :=
  Σ b : V, {p : G.Walk b b // p.IsCycle ∧ p.length ≤ m}

instance [Fintype V] (G : SimpleGraph V) (m : ℕ) : Fintype (ShortCycle G m) := by
  classical
  letI : DecidableRel G.Adj := Classical.decRel _
  unfold ShortCycle
  letI (b : V) : Fintype {p : G.Walk b b // p.IsCycle ∧ p.length ≤ m} :=
    Fintype.ofInjective
      (fun p => (⟨p.val,Nat.lt_succ_of_le p.property.2⟩ : {q : G.Walk b b // q.length < m+1}))
      (by intro p q h; apply Subtype.ext; exact congrArg (fun x : {r : G.Walk b b // r.length < m+1} => x.val) h)
  infer_instance

def transferShortCycle (m : ℕ)
    (h : ∀ c : ShortCycle H m, ∀ e ∈ c.2.val.edges, e ∈ G.edgeSet)
    (c : ShortCycle H m) : ShortCycle G m :=
  ⟨c.1,⟨c.2.val.transfer G (h c),⟨c.2.property.1.transfer (h c),
    by simpa only [SimpleGraph.Walk.length_transfer] using c.2.property.2⟩⟩⟩

theorem transferShortCycle_injective (m : ℕ)
    (h : ∀ c : ShortCycle H m, ∀ e ∈ c.2.val.edges, e ∈ G.edgeSet) :
    Function.Injective (transferShortCycle m h) := by
  rintro ⟨b,p⟩ ⟨b',q⟩ he
  have hb : b = b' := congrArg Sigma.fst he
  subst b'
  have heq : p.val.transfer G (h ⟨b,p⟩) = q.val.transfer G (h ⟨b,q⟩) := by
    unfold transferShortCycle at he
    exact congrArg Subtype.val (eq_of_heq ((Sigma.mk.inj_iff.mp he).2))
  let ht (r : G.Walk b b) (hr : ∀ e ∈ r.edges, e ∈ H.edgeSet) : H.Walk b b :=
    r.transfer H hr
  have he1 : p.val = q.val := by
    have hp : ∀ e ∈ (p.val.transfer G (h ⟨b,p⟩)).edges, e ∈ H.edgeSet := by
      rw [SimpleGraph.Walk.edges_transfer]
      exact p.val.edges_subset_edgeSet
    have hq : ∀ e ∈ (q.val.transfer G (h ⟨b,q⟩)).edges, e ∈ H.edgeSet := by
      rw [SimpleGraph.Walk.edges_transfer]
      exact q.val.edges_subset_edgeSet
    have hh : ht _ hp = ht _ hq := by
      unfold ht
      congr 1
    simpa only [ht,SimpleGraph.Walk.transfer_transfer,SimpleGraph.Walk.transfer_self] using hh
  have hsub : p = q := Subtype.ext he1
  subst q
  rfl

theorem shortCycle_count_decreases [Fintype V] (m : ℕ) (e : Sym2 V)
    (h : ∀ c : ShortCycle H m, ∀ d ∈ c.2.val.edges, d ∈ G.edgeSet)
    (havoid : ∀ c : ShortCycle H m, e ∉ c.2.val.edges)
    (cold : ShortCycle G m) (hbad : e ∈ cold.2.val.edges) :
    Fintype.card (ShortCycle H m) < Fintype.card (ShortCycle G m) := by
  apply Fintype.card_lt_of_injective_of_not_mem (transferShortCycle m h)
    (transferShortCycle_injective m h) (b:=cold)
  rintro ⟨c,hc⟩
  have hh : e ∈ (transferShortCycle m h c).2.val.edges := hc ▸ hbad
  change e ∈ (c.2.val.transfer G (h c)).edges at hh
  rw [SimpleGraph.Walk.edges_transfer] at hh
  exact havoid c hh

end
end FarmerJohnson.CK
#print axioms FarmerJohnson.CK.transferShortCycle_injective
#print axioms FarmerJohnson.CK.shortCycle_count_decreases
