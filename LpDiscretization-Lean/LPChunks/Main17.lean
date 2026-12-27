import LPChunks.Main09
import LPChunks.Main14
import LPChunks.Main16
open scoped BigOperators


namespace PTInterlace
open scoped BigOperators

/-- Convert the common conjugate-power estimate to the form required
by the finite matrix interpolation theorem. -/
theorem normal_vector_interpolation_budget {I : Type*} [Fintype I]
    (Q R B : ℝ) (lam z : I → ℝ) (hQ : 2 ≤ Q) (hR : 0 < R)
    (hB : 1 ≤ B) (hlam : ∀ i, 0 ≤ lam i)
    (hcap : ∀ i, lam i*R^Q ≤ 1)
    (hbudget : (∑ i, lam i*|z i|^Q) ≤ B) :
    (∑ i, |lam i*(|z i|^(Q-2)*z i)|^(Q/(Q-1))) ≤
      (B/R)^(Q/(Q-1)) := by
  let s := Q/(Q-1)
  let S := ∑ i, |lam i*(|z i|^(Q-2)*z i)|^s
  have h : R^s*S ≤ B^s :=
    normal_vector_power_bound Q R B lam z hQ hR hB hlam hcap hbudget
  change S ≤ (B/R)^s
  rw [Real.div_rpow (by linarith : 0 ≤ B) hR.le]
  apply (le_div_iff₀ (Real.rpow_pos_of_pos hR s)).2
  rw [mul_comm S (R^s)]
  exact h

/-- Row and column hypotheses of interpolation for the actual matrix
of normal coefficients. The row budget follows from feasibility and
the multiplier cap; the column budget is the balancing estimate. -/
theorem normal_matrix_interpolation_budgets
    {I K : Type*} [Fintype I] [Fintype K]
    (Q R B : ℝ) (lam : I → ℝ) (z : I → K → ℝ)
    (hQ : 2 ≤ Q) (hR : 0 < R) (hB : 1 ≤ B)
    (hlam : ∀ i, 0 ≤ lam i) (hcap : ∀ i, lam i*R^Q ≤ 1)
    (hfeas : ∀ i, (∑ j, |z i j|^Q) ≤ R^Q)
    (hcol : ∀ j, (∑ i, lam i*|z i j|^Q) ≤ B) :
    let E := fun i j => lam i*(|z i j|^(Q-2)*z i j)
    (∀ i, (∑ j, |E i j|^(Q/(Q-1))) ≤ (B/R)^(Q/(Q-1))) ∧
    (∀ j, (∑ i, |E i j|^(Q/(Q-1))) ≤ (B/R)^(Q/(Q-1))) := by
  dsimp only
  constructor
  · intro i
    apply normal_vector_interpolation_budget Q R B (fun _ : K => lam i)
      (z i) hQ hR hB (fun _ => hlam i) (fun _ => hcap i)
    calc
      (∑ j, lam i*|z i j|^Q) = lam i*(∑ j, |z i j|^Q) :=
        (Finset.mul_sum (Finset.univ : Finset K) (fun j => |z i j|^Q) (lam i)).symm
      _ ≤ lam i*R^Q := mul_le_mul_of_nonneg_left (hfeas i) (hlam i)
      _ ≤ 1 := hcap i
      _ ≤ B := hB
  · intro j
    exact normal_vector_interpolation_budget Q R B lam (fun i => z i j)
      hQ hR hB hlam hcap (hcol j)

/-- Normal coefficient matrix acting on the full weighted input.
This is the matrix form of the normal equation in the paper. -/
theorem interlace_normal_matrix_action
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {M : ℕ} (H : E →ₗ[ℝ] (Fin M → ℝ))
    (Q lam : ℝ) (a v x : E)
    (hn : innerₗ E (a-v) = lam • momentGradient H Q v) :
    @inner ℝ E _ v x =
      @inner ℝ E _ a x -
        ∑ j : Fin M, (lam*(|H v j|^(Q-2)*H v j))*H x j := by
  have h := LinearMap.congr_fun hn x
  change @inner ℝ E _ (a-v) x =
    lam*(∑ j : Fin M, (|H v j|^(Q-2)*H v j)*H x j) at h
  rw [inner_sub_left, Finset.mul_sum] at h
  have he : (∑ j : Fin M, lam*((|H v j|^(Q-2)*H v j)*H x j)) =
      ∑ j : Fin M, (lam*(|H v j|^(Q-2)*H v j))*H x j := by
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [he] at h
  linarith only [h]

/-- Combining the matrix budgets with interpolation yields the
cross-family error estimate in the exact power-sum form. The
input is not restricted to the retained set of rows. -/
theorem interlace_normal_matrix_error
    {I K : Type*} [Fintype I] [Fintype K]
    (Q a R B X : ℝ) (lam : I → ℝ) (z : I → K → ℝ) (x : K → ℝ)
    (hQ : 2 ≤ Q) (ha : 1 < a) (haQ : a < Q)
    (hR : 0 < R) (hB : 1 ≤ B) (hX : 0 < X)
    (hlam : ∀ i, 0 ≤ lam i) (hcap : ∀ i, lam i*R^Q ≤ 1)
    (hfeas : ∀ i, (∑ j, |z i j|^Q) ≤ R^Q)
    (hcol : ∀ j, (∑ i, lam i*|z i j|^Q) ≤ B)
    (hx : (∑ j, |x j|^a) ≤ X^a) :
    (∑ i, |∑ j, (lam i*(|z i j|^(Q-2)*z i j))*x j|^(1/(1/a-1/Q))) ≤
      ((B/R)*X)^(1/(1/a-1/Q)) := by
  obtain ⟨hr,hc⟩ := normal_matrix_interpolation_budgets Q R B lam z
    hQ hR hB hlam hcap hfeas hcol
  exact interlace_operator_power_bound
    (fun i j => lam i*(|z i j|^(Q-2)*z i j)) x Q a (B/R) X
    hQ ha haQ (div_pos (by linarith) hR) hX hr hc hx

#print axioms normal_vector_interpolation_budget
#print axioms normal_matrix_interpolation_budgets
#print axioms interlace_normal_matrix_action
#print axioms interlace_normal_matrix_error

end PTInterlace

