import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

open scoped BigOperators

namespace PTHeight


-- Run 407: avoid importing the whole Mathlib environment through Coloring.
-- The explicit witness below is definitionally the same saturation condition.
set_option maxHeartbeats 200000

theorem rooted_orient_coloring (M : ℕ) (x : Fin M → ℝ)
    (hs : ∃ S : Finset (Fin M), M ≤ 2*S.card ∧ ∀ i ∈ S, |x i| = 1) :
    ∃ e : ℝ, (e = 1 ∨ e = -1) ∧
      M ≤ 4*((Finset.univ.filter (fun i : Fin M => 1+e*x i = 0)).card) := by
  classical
  obtain ⟨S,hS,hx⟩ := hs
  let A := S.filter (fun i => x i = -1)
  let B := S.filter (fun i => ¬ x i = -1)
  have hAB : A.card+B.card = S.card :=
    @Finset.filter_card_add_filter_neg_card_eq_card (Fin M) S (fun i => x i = -1) _ _
  have hB : ∀ i ∈ B, x i = 1 := by
    intro i hi
    have h := Finset.mem_filter.mp hi
    have he := hx i h.1
    rcases le_total 0 (x i) with hp | hn
    · rwa [abs_of_nonneg hp] at he
    · rw [abs_of_nonpos hn] at he
      exact (h.2 (by linarith only [he])).elim
  by_cases ha : B.card ≤ A.card
  · refine ⟨1,Or.inl rfl,?_⟩
    have hsub : A ⊆ Finset.univ.filter (fun i : Fin M => 1+(1:ℝ)*x i = 0) := by
      intro i hi
      simp [ (Finset.mem_filter.mp hi).2 ]
    have hc := Finset.card_le_card hsub
    omega
  · refine ⟨-1,Or.inr rfl,?_⟩
    have hsub : B ⊆ Finset.univ.filter (fun i : Fin M => 1+(-1:ℝ)*x i = 0) := by
      intro i hi
      simp [hB i hi]
    have hc := Finset.card_le_card hsub
    omega


/-- Orientation uses only scalar cube data, not the probabilistic walk. -/
theorem rooted_scalar_nonnegative_weights {I : Type*} (M : ℕ)
    (v : I → Fin M → ℝ) (T : I → ℝ)
    (x : Fin M → ℝ) (hx : ∀ i, -1 ≤ x i ∧ x i ≤ 1)
    (hs : ∃ S : Finset (Fin M), M ≤ 2*S.card ∧ ∀ i ∈ S, |x i| = 1)
    (hv : ∀ j, |∑ i : Fin M, x i*v j i| ≤ T j) :
    ∃ w : Fin M → ℝ, (∀ i, 0 ≤ w i ∧ w i ≤ 2) ∧
      4*((Finset.univ.filter (fun i : Fin M => w i ≠ 0)).card) ≤ 3*M ∧
      ∀ j, |∑ i : Fin M, (w i-1)*v j i| ≤ T j := by
  classical
  obtain ⟨e,he,hzeros⟩ := rooted_orient_coloring M x hs
  let w : Fin M → ℝ := fun i => 1+e*x i
  refine ⟨w,?_,?_,?_⟩
  · intro i
    have hi := hx i
    rcases he with rfl | rfl <;> dsimp [w] <;> constructor <;> linarith only [hi.1,hi.2]
  · have hcard : (Finset.univ.filter (fun i : Fin M => w i = 0)).card +
        (Finset.univ.filter (fun i : Fin M => w i ≠ 0)).card = M := by
      simpa only [Finset.card_univ, Fintype.card_fin] using
        (@Finset.filter_card_add_filter_neg_card_eq_card (Fin M)
          Finset.univ (fun i => w i = 0) _ _)
    change M ≤ 4*((Finset.univ.filter (fun i : Fin M => w i = 0)).card) at hzeros
    omega
  · intro j
    have hident : (∑ i : Fin M, (w i-1)*v j i) =
        e*(∑ i : Fin M, x i*v j i) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      dsimp [w]
      ring
    rw [hident,abs_mul]
    have ha : |e| = 1 := by rcases he with rfl | rfl <;> norm_num
    rw [ha,one_mul]
    exact hv j


#print axioms rooted_orient_coloring
#print axioms rooted_scalar_nonnegative_weights

end PTHeight

