import LPChunks.PursuitInterpolation
import LPChunks.PursuitGramIntegration

open scoped BigOperators

namespace PTInterlace

/-- The reciprocal exponents for B: l^((2r)') → l^(2r). The
conjugate of r is allowed to be strictly between one and two. -/
theorem pursuit_matrix_exponents (r : ℝ) (hr : 1 < r) :
    let t := r/(r-1)
    let a := (2*r)/(2*r-1)
    1 < t ∧ 1 < a ∧ a < t ∧ t/(t-1) = r ∧
      1/(1/a-1/t) = 2*r := by
  dsimp only
  have h0 : 0 < r := by linarith
  have h1 : 0 < r-1 := by linarith
  have h2 : 0 < 2*r-1 := by linarith
  have ht : 1 < r/(r-1) := (lt_div_iff₀ h1).2 (by linarith)
  have ha : 1 < (2*r)/(2*r-1) := (lt_div_iff₀ h2).2 (by linarith)
  have hat : (2*r)/(2*r-1) < r/(r-1) := by
    apply (div_lt_div_iff₀ h2 h1).2
    nlinarith only [h0]
  have ht' : r/(r-1)-1 = 1/(r-1) := by
    field_simp [ne_of_gt h1]
  have hconj : (r/(r-1))/(r/(r-1)-1) = r := by
    rw [ht']
    field_simp [ne_of_gt h1]
  have hgap : 1/((2*r)/(2*r-1))-1/(r/(r-1)) = 1/(2*r) := by
    field_simp [ne_of_gt h0, ne_of_gt h1, ne_of_gt h2]
    ring
  exact ⟨ht,ha,hat,hconj,by rw [hgap]; simp⟩

/-- The normal coefficient bound in root form implies the
corresponding power budget, including a zero coefficient vector. -/
theorem pursuit_dual_power_budget {M : ℕ} (Q A : ℝ)
    (hQ : 2 ≤ Q) (_hA : 0 ≤ A) (b : Fin M → ℝ)
    (h : pursuitDualCost Q b ≤ A) :
    (∑ j, |b j|^(Q/(Q-1))) ≤ A^(Q/(Q-1)) := by
  have hq : 0 < Q := by linarith
  have hq1 : 0 < Q-1 := by linarith
  let S := ∑ j, |b j|^(Q/(Q-1))
  have hS : 0 ≤ S := Finset.sum_nonneg (fun j _ => Real.rpow_nonneg (abs_nonneg (b j)) _)
  change S^((Q-1)/Q) ≤ A at h
  have hp := Real.rpow_le_rpow (Real.rpow_nonneg hS _) h (div_nonneg hq.le hq1.le)
  have he : ((Q-1)/Q)*(Q/(Q-1)) = 1 := by
    field_simp [ne_of_gt hq, ne_of_gt hq1]
  rw [← Real.rpow_mul hS, he, Real.rpow_one] at hp
  exact hp

/-- Symmetric Gram row and column budgets imply the required
operator bound at the doubled exponent, with no cardinality loss. -/
theorem pursuit_matrix_normal_budget {M : ℕ}
    (B : Fin M → Fin M → ℝ) (r P A : ℝ) (hr : 1 < r)
    (hP : 0 < P) (hA : 0 < A)
    (hsym : ∀ i j, B i j = B j i)
    (hrow : ∀ i, (∑ j, |B i j|^r) ≤ P^r)
    (beta : Fin M → ℝ) (hb : pursuitDualCost (2*r) beta ≤ A) :
    (∑ i, |∑ j, B i j*beta j|^(2*r)) ≤ (P*A)^(2*r) := by
  obtain ⟨ht,ha,hat,hconj,hgap⟩ := pursuit_matrix_exponents r hr
  have hcol : ∀ j, (∑ i, |B i j|^r) ≤ P^r := by
    intro j
    calc
      (∑ i, |B i j|^r) = ∑ i, |B j i|^r := by
        apply Finset.sum_congr rfl
        intro i _
        rw [hsym i j]
      _ ≤ P^r := hrow j
  have hx := pursuit_dual_power_budget (2*r) A (by linarith) hA.le beta hb
  have h := interlace_operator_power_bound_general B beta
    (r/(r-1)) ((2*r)/(2*r-1)) P A ht ha hat hP hA
    (fun i => by rw [hconj]; exact hrow i)
    (fun j => by rw [hconj]; exact hcol j) hx
  rwa [hgap] at h

#print axioms pursuit_matrix_exponents
#print axioms pursuit_dual_power_budget
#print axioms pursuit_matrix_normal_budget

end PTInterlace

