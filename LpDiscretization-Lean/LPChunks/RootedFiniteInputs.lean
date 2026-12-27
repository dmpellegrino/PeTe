import LPChunks.RootedFiniteBudget

open scoped BigOperators

namespace PTHeight

set_option maxHeartbeats 40000
set_option synthInstance.maxHeartbeats 2000

/-- Assemble the finite threshold data before importing the partial
coloring theorem. Exact constraints have threshold zero. -/
theorem rooted_finite_threshold_inputs {B C : Type*} [Fintype B] [Fintype C]
    (M : ℕ) (lam : B → ℝ)
    (hlam : ∀ b, 0 ≤ lam b)
    (hb : (∑ b, Real.exp (-(lam b)^2/16)) ≤ (M:ℝ)/64)
    (hc : (Fintype.card C:ℝ) ≤ (M:ℝ)/64) :
    let L : B ⊕ C → ℝ := Sum.elim lam (fun _ => 0)
    (∀ j, 0 ≤ L j) ∧
      Summable (fun j => Real.exp (-(L j)^2/16)) ∧
      (∑' j, Real.exp (-(L j)^2/16)) ≤ (M:ℝ)/16 := by
  intro L
  refine ⟨?_, ?_, rooted_finite_threshold_budget (C := C) M lam hb hc⟩
  · intro j
    cases j with
    | inl b => exact hlam b
    | inr c => exact le_rfl
  · exact Summable.of_finite

#print axioms rooted_finite_threshold_inputs

end PTHeight

