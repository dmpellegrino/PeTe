import RosWeightedRowDiagonal
open Finset
namespace RosWeighted
noncomputable section
variable {I X Q E : Type} [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X]
    [Nonempty X] [Fintype Q] [DecidableEq Q] [Nonempty Q]
    [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]

def samplePhaseChange (t : I × X) (τ : Equiv.Perm Q) : RowSample I X Q ≃ RowSample I X Q where
  toFun ω := (ω.1,fun u => if u=t then τ (ω.2 u) else ω.2 u)
  invFun ω := (ω.1,fun u => if u=t then τ.symm (ω.2 u) else ω.2 u)
  left_inv ω := by
    apply Prod.ext
    · rfl
    · funext u; by_cases hu : u=t <;> simp [hu]
  right_inv ω := by
    apply Prod.ext
    · rfl
    · funext u; by_cases hu : u=t <;> simp [hu]

def rowTerm (v : I → X → Q → E) (ω : RowSample I X Q) (s : X) (i : I) : E :=
  v i (ω.1 i s) (ω.2 (i,s))

theorem rowTerm_cross_zero (v : I → X → Q → E) (τ : Equiv.Perm Q)
    (hτ : ∀ i x q, v i x (τ q) = - v i x q) (s : X) (i j : I) (hij : i ≠ j) :
    ∑ ω : RowSample I X Q, @inner ℝ E _ (rowTerm v ω s i) (rowTerm v ω s j) = 0 := by
  classical
  let e := samplePhaseChange (i,s) τ
  have hi (ω : RowSample I X Q) : rowTerm v (e ω) s i = - rowTerm v ω s i := by
    simp [e,samplePhaseChange,rowTerm,hτ]
  have hj (ω : RowSample I X Q) : rowTerm v (e ω) s j = rowTerm v ω s j := by
    simp [e,samplePhaseChange,rowTerm,Ne.symm hij]
  have h := e.sum_comp (fun ω => @inner ℝ E _ (rowTerm v ω s i) (rowTerm v ω s j))
  simp_rw [hi,hj,inner_neg_left, sum_neg_distrib] at h
  linarith

theorem row_variance (v : I → X → Q → E) (τ : Equiv.Perm Q)
    (hτ : ∀ i x q, v i x (τ q) = - v i x q)
    (w : I → X → ℝ) (hw : ∀ i x q, ‖v i x q‖^2 = w i x) (s : X) :
    (∑ ω : RowSample I X Q, ‖sampledRow v ω s‖^2)/(Fintype.card (RowSample I X Q):ℝ) =
      ∑ i, (∑ x, w i x)/(Fintype.card X:ℝ) := by
  classical
  have hpoint (ω : RowSample I X Q) : ‖sampledRow v ω s‖^2 =
      ∑ i, ∑ j, @inner ℝ E _ (rowTerm v ω s i) (rowTerm v ω s j) := by
    rw [← real_inner_self_eq_norm_sq]
    change @inner ℝ E _ (∑ i, rowTerm v ω s i) (∑ j, rowTerm v ω s j) = _
    rw [sum_inner]
    simp_rw [inner_sum]
  simp_rw [hpoint]
  rw [sum_comm]
  rw [sum_div]
  apply sum_congr rfl
  intro i hi
  rw [sum_comm]
  have hdiag : (∑ j : I, ∑ ω : RowSample I X Q,
      @inner ℝ E _ (rowTerm v ω s i) (rowTerm v ω s j)) =
        ∑ ω : RowSample I X Q, @inner ℝ E _ (rowTerm v ω s i) (rowTerm v ω s i) := by
    apply sum_eq_single i
    · intro j hj hji
      exact rowTerm_cross_zero v τ hτ s i j (Ne.symm hji)
    · simp
  rw [hdiag]
  simp_rw [real_inner_self_eq_norm_sq,rowTerm,hw]
  exact column_expectation (Q := Q) (w i) i s

#print axioms row_variance
end
end RosWeighted
