module
public import APSS_ConnectedMassManuscript
public section
open scoped BigOperators
open Relation
namespace APSS

theorem induced_reachable_chain {ι : Type*} (N : ι → Finset ι) (S : Finset ι)
    {a b : ι} (ha : a ∈ S) (hab : ReflTransGen (inducedAdjacent N S) a b) :
    ∃ l : List ι, l.head? = some a ∧ b ∈ l ∧
      (∀ c ∈ l, c ∈ S) ∧ l.IsChain (fun x y => y ∈ N x) := by
  classical
  induction hab using ReflTransGen.head_induction_on with
  | refl => exact ⟨[b],by simp,by simp,by simpa using ha,by simp⟩
  | @head a c hac hcb ih =>
    obtain ⟨l,hl,hb,hmem,hchain⟩ := ih hac.2.1
    cases l with
    | nil => simp at hl
    | cons d l =>
      have he : d = c := by simpa using hl
      subst d
      refine ⟨a::c::l,rfl,by simp [hb],?_,List.isChain_cons_cons.mpr ⟨hac.2.2,hchain⟩⟩
      intro e he
      rcases List.mem_cons.mp he with rfl | he
      · exact hac.1
      · exact hmem e he

theorem cutConnected_chainConnected {ι : Type*} [DecidableEq ι]
    (N : ι → Finset ι) (S : Finset ι) (hc : CutConnected N S) :
    ChainConnected N S := by
  classical
  intro a ha b hb
  let T := supportComponent N S a
  have hT : T.Nonempty := ⟨a,component_mem_self N S ha⟩
  have hsub : T ⊆ S := component_subset N S a
  have he : T = S := by
    by_contra h
    have hlt : T ⊂ S := Finset.ssubset_iff_subset_ne.mpr ⟨hsub,h⟩
    obtain ⟨x,hx,y,hy,hyn,hxy⟩ := hc T hT hlt
    have hx' := Finset.mem_filter.mp hx
    exact hyn (Finset.mem_filter.mpr ⟨hy,hx'.2.tail ⟨hx'.1,hy,hxy⟩⟩)
  have hb' : b ∈ T := he.symm ▸ hb
  exact induced_reachable_chain N S ha (Finset.mem_filter.mp hb').2

theorem cutConnected_iff_chainConnected {ι : Type*} [DecidableEq ι]
    (N : ι → Finset ι) (S : Finset ι) :
    CutConnected N S ↔ ChainConnected N S :=
  ⟨cutConnected_chainConnected N S,chainConnected_cutConnected N S⟩

/-- The literal connected-set tests of the manuscript use chains. -/
@[expose] def columnMassTestsChain {m n : ℕ} (B M : Fin m → Fin n → ℝ)
    (p v R V : ℝ) : Prop :=
  ∀ S : Finset (Fin n), S.Nonempty → ChainConnected (columnNeighbors B) S →
    ∀ x : Fin n → ℝ, ∀ y : Fin m → ℝ,
      (∀ j ∉ S, x j = 0) →
      (∑ j, |x j|^p ≤ 1) → (∑ i, |y i|^v ≤ 1) →
      (∀ j, |x j|^p ≤ R/(S.card:ℝ)) → (∀ i, |y i|^v ≤ R/(S.card:ℝ)) →
      |massBilinear M x y| ≤ V

theorem columnMassTests_iff_chain {m n : ℕ} (B M : Fin m → Fin n → ℝ)
    (p v R V : ℝ) :
    columnMassTests B M p v R V ↔ columnMassTestsChain B M p v R V := by
  constructor
  · intro h S hs hc
    exact h S hs (chainConnected_cutConnected _ _ hc)
  · intro h S hs hc
    exact h S hs (cutConnected_chainConnected _ _ hc)

theorem connected_mass_manuscript_chain {m n : ℕ} (B M : Fin m → Fin n → ℝ)
    {p q u V : ℝ} (hp : 1 < p) (hpq : p ≤ q) (hq2 : q < 2) (hu : 0 < u)
    (hV : 0 ≤ V) (hSupport : ∀ i j, B i j = 0 → M i j = 0)
    (hcol : ∀ j, ((columnSupport B j).card : ℝ) ≤ Real.exp (2*q*u))
    (hrow : ∀ i, ((rowSupport B i).card : ℝ) ≤ Real.exp (2*(p/(p-1))*u))
    (htests₁ : columnMassTestsChain B M p (q/(q-1)) (Real.exp ((1-q/2)*u/2)) V)
    (htests₂ : columnMassTestsChain (fun j i => B i j) (fun j i => M i j)
      (q/(q-1)) p (Real.exp ((1-q/2)*u/2)) V) :
    matrixOperator p q M ≤ 24*((p/(p-1))/(1-q/2))^(1/q)*V :=
  connected_mass_manuscript B M hp hpq hq2 hu hV hSupport hcol hrow
    ((columnMassTests_iff_chain _ _ _ _ _ _).2 htests₁)
    ((columnMassTests_iff_chain _ _ _ _ _ _).2 htests₂)

#print axioms induced_reachable_chain
#print axioms cutConnected_chainConnected
#print axioms cutConnected_iff_chainConnected
#print axioms columnMassTests_iff_chain
#print axioms connected_mass_manuscript_chain
end APSS
