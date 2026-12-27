import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Push
import Lean.Elab.Tactic.Omega

open scoped BigOperators

namespace PTColoring

/-- The cube with a prescribed number of saturated coordinates is closed.
The count condition is written without rounding: M ≤ 2 * card S. -/
def saturated (M : ℕ) : Set (Fin M → ℝ) :=
  {x | ∃ S : Finset (Fin M), M ≤ 2*S.card ∧ ∀ i ∈ S, |x i| = 1}

theorem saturated_closed (M : ℕ) : IsClosed (saturated M) := by
  classical
  let F : Finset (Fin M) → Set (Fin M → ℝ) := fun S =>
    if M ≤ 2*S.card then ⋂ i ∈ S, {x | |x i| = 1} else ∅
  have hF : saturated M = ⋃ S, F S := by
    ext x
    simp [saturated, F, Set.mem_iUnion, Set.mem_iInter]
  rw [hF]
  apply isClosed_iUnion_of_finite
  intro S
  dsimp [F]
  split_ifs
  · apply isClosed_iInter
    intro i
    apply isClosed_iInter
    intro _
    exact isClosed_eq (continuous_apply i).abs continuous_const
  · exact isClosed_empty

#print axioms saturated_closed

/-- Countable (indeed arbitrary) extension of the finite exact partial
coloring theorem. The finite coloring theorem itself is an explicit
hypothesis, not yet formalized. -/
theorem scalar_partial_coloring_extension {ι : Type*} (M : ℕ)
    (v : ι → Fin M → ℝ) (threshold : ι → ℝ)
    (hfinite : ∀ S : Finset ι, ∃ x : Fin M → ℝ,
      (∀ i, -1 ≤ x i ∧ x i ≤ 1) ∧ x ∈ saturated M ∧
      ∀ j ∈ S, |∑ i : Fin M, x i * v j i| ≤ threshold j) :
    ∃ x : Fin M → ℝ, (∀ i, -1 ≤ x i ∧ x i ≤ 1) ∧
      x ∈ saturated M ∧ ∀ j, |∑ i : Fin M, x i * v j i| ≤ threshold j := by
  classical
  let C : Set (Fin M → ℝ) := Set.Icc (fun _ => -1) (fun _ => 1)
  let T : ι → Set (Fin M → ℝ) := fun j =>
    {x | |∑ i : Fin M, x i * v j i| ≤ threshold j}
  have hC : IsCompact (C ∩ saturated M) :=
    isCompact_Icc.inter_right (saturated_closed M)
  have hT : ∀ j, IsClosed (T j) := by
    intro j
    exact isClosed_le (continuous_finset_sum _ (fun i _ =>
      (continuous_apply i).mul continuous_const)).abs continuous_const
  have hfin : ∀ S : Finset ι, ((C ∩ saturated M) ∩ ⋂ j ∈ S, T j).Nonempty := by
    intro S
    obtain ⟨x, hx, hs, ht⟩ := hfinite S
    refine ⟨x, ⟨⟨?_, hs⟩, ?_⟩⟩
    · exact ⟨fun i => (hx i).1, fun i => (hx i).2⟩
    · simp only [Set.mem_iInter]
      exact ht
  obtain ⟨x, hx, ht⟩ := hC.inter_iInter_nonempty T hT hfin
  refine ⟨x, fun i => ⟨hx.1.1 i, hx.1.2 i⟩, hx.2, ?_⟩
  intro j
  exact Set.mem_iInter.mp ht j

#print axioms scalar_partial_coloring_extension


/-- Manuscript scalar partial coloring: the summable exponential budget
passes to every finite subsystem. The finite exact coloring theorem
remains an explicit external dependency. -/
theorem scalar_partial_coloring_budget {ι : Type*} (M : ℕ)
    (v : ι → Fin M → ℝ) (lam : ι → ℝ)
    (hlam : ∀ j, 0 ≤ lam j)
    (hsum : Summable (fun j => Real.exp (-(lam j)^2/16)))
    (hbudget : (∑' j, Real.exp (-(lam j)^2/16)) ≤ (M : ℝ)/16)
    (hfinite : ∀ S : Finset ι,
      (∀ j ∈ S, 0 ≤ lam j) →
      (∑ j ∈ S, Real.exp (-(lam j)^2/16)) ≤ (M : ℝ)/16 →
      ∃ x : Fin M → ℝ, (∀ i, -1 ≤ x i ∧ x i ≤ 1) ∧
        x ∈ saturated M ∧ ∀ j ∈ S,
          |∑ i : Fin M, x i * v j i| ≤
            lam j * Real.sqrt (∑ i : Fin M, (v j i)^2)) :
    ∃ x : Fin M → ℝ, (∀ i, -1 ≤ x i ∧ x i ≤ 1) ∧
      x ∈ saturated M ∧ ∀ j,
        |∑ i : Fin M, x i * v j i| ≤
          lam j * Real.sqrt (∑ i : Fin M, (v j i)^2) := by
  apply scalar_partial_coloring_extension M v
    (fun j => lam j * Real.sqrt (∑ i : Fin M, (v j i)^2))
  intro S
  apply hfinite S (fun j _ => hlam j)
  exact (hsum.sum_le_tsum S (fun j _ => (Real.exp_pos _).le)).trans hbudget

#print axioms scalar_partial_coloring_budget

end PTColoring

