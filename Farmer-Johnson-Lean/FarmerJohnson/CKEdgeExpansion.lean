import FarmerJohnson.CKExpanderOscillation

/-! Convert cubic edge expansion to the one-step neighborhood growth
used in the tail argument. An oriented crossing edge is counted once,
by its endpoint outside the vertex subset. -/
open scoped BigOperators
namespace FarmerJohnson.CK
noncomputable section
variable {V : Type*} [Fintype V]

def outsideNbrs (adj : V → V → Prop) (A : Finset V) : Finset V := by
  classical
  exact closedNbrs adj A \ A

def degree (adj : V → V → Prop) (v : V) : ℕ := by
  classical
  exact (Finset.univ.filter (adj v)).card

def boundaryCount (adj : V → V → Prop) (A : Finset V) : ℕ := by
  classical
  exact ∑ v ∈ outsideNbrs adj A, (A.filter (adj v)).card

theorem boundaryCount_le_degree (adj : V → V → Prop) (A : Finset V) (D : ℕ)
    (hD : ∀ v, degree adj v ≤ D) :
    boundaryCount adj A ≤ D*(outsideNbrs adj A).card := by
  classical
  unfold boundaryCount
  calc
    _ ≤ ∑ v ∈ outsideNbrs adj A, D := by
      apply Finset.sum_le_sum
      intro v _
      have h : (A.filter (adj v)).card ≤ degree adj v := by
        unfold degree
        apply Finset.card_le_card
        intro w hw
        simp only [Finset.mem_filter,Finset.mem_univ,true_and] at *
        exact hw.2
      exact h.trans (hD v)
    _ = _ := by simp [Nat.mul_comm]

theorem closedNbrs_card_eq (adj : V → V → Prop) (A : Finset V) :
    (outsideNbrs adj A).card+A.card = (closedNbrs adj A).card := by
  classical
  apply Finset.card_sdiff_add_card_eq_card
  intro v hv
  exact (mem_closedNbrs adj A v).mpr (Or.inl hv)

/-- Cubic edge expansion h implies closed-neighborhood growth 1+h/3. -/
theorem cubic_edge_expansion_neighborhood (adj : V → V → Prop) (h : ℝ)
    (hD : ∀ v, degree adj v ≤ 3)
    (hexp : ∀ A : Finset V, A.Nonempty → 2*A.card ≤ Fintype.card V →
      h*(A.card:ℝ) ≤ (boundaryCount adj A:ℝ)) :
    ∀ A : Finset V, 2*A.card ≤ Fintype.card V →
      (1+h/3)*(A.card:ℝ) ≤ ((closedNbrs adj A).card:ℝ) := by
  intro A hA
  by_cases hn : A.Nonempty
  · have hb := hexp A hn hA
    have hB : (boundaryCount adj A:ℝ) ≤ 3*((outsideNbrs adj A).card:ℝ) := by
      exact_mod_cast boundaryCount_le_degree adj A 3 hD
    have hc : ((outsideNbrs adj A).card:ℝ)+(A.card:ℝ) = ((closedNbrs adj A).card:ℝ) := by
      exact_mod_cast closedNbrs_card_eq adj A
    calc
      (1+h/3)*(A.card:ℝ) = (A.card:ℝ)+h*(A.card:ℝ)/3 := by ring
      _ ≤ (A.card:ℝ)+((outsideNbrs adj A).card:ℝ) := by linarith
      _ = _ := by linarith
  · have hz := Finset.not_nonempty_iff_eq_empty.mp hn
    rw [hz]
    simp

/-- Exact oscillation estimate expressed in terms of the cubic
edge-expansion constant supplied by the graph. -/
theorem cubic_expander_fiber_oscillation [Nonempty V] (adj : V → V → Prop)
    (g : V → ℝ) (δ p h : ℝ) (hδ : 0 < δ) (hp : 1 ≤ p) (hh : 0 < h)
    (hg : ∀ v w, adj v w → |g v-g w| ≤ δ)
    (hD : ∀ v, degree adj v ≤ 3)
    (hexp : ∀ A : Finset V, A.Nonempty → 2*A.card ≤ Fintype.card V →
      h*(A.card:ℝ) ≤ (boundaryCount adj A:ℝ)) :
    Real.rpow (fiberMoment g (fiberMean g) p) (1/p) ≤
      2*Real.rpow (∑' k : ℕ, powerIncrement p k * ((1+h/3)^k)⁻¹) (1/p)*δ :=
  expander_fiber_oscillation adj g δ p (1+h/3) hδ hp (by linarith)
    hg (cubic_edge_expansion_neighborhood adj h hD hexp)

end
end FarmerJohnson.CK
#print axioms FarmerJohnson.CK.boundaryCount_le_degree
#print axioms FarmerJohnson.CK.closedNbrs_card_eq
#print axioms FarmerJohnson.CK.cubic_edge_expansion_neighborhood
#print axioms FarmerJohnson.CK.cubic_expander_fiber_oscillation
