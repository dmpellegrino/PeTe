import LPChunks.ProfileEnergyBridge

open scoped BigOperators

namespace PTWeightedRecord

/-- Weighted Cauchy--Schwarz: the relevant budget for the actual
records is the sum of squared thresholds, not their cardinality. -/
theorem weighted_record_cs {C : Type*} [Fintype C]
    (lam a : C → ℝ) (L E : ℝ)
    (hL : (∑ c, (lam c)^2) ≤ L)
    (hE : (∑ c, (a c)^2) ≤ E) :
    (∑ c, lam c * a c)^2 ≤ L*E := by
  classical
  have hn : 0 ≤ ∑ c, (a c)^2 :=
    Finset.sum_nonneg (fun c _ => sq_nonneg (a c))
  have hL0 : 0 ≤ L :=
    (Finset.sum_nonneg (fun c _ => sq_nonneg (lam c))).trans hL
  calc
    _ ≤ (∑ c, (lam c)^2)*(∑ c, (a c)^2) := by
      exact Finset.sum_mul_sq_le_sq_mul_sq
        (s := (Finset.univ : Finset C)) (f := lam) (g := a)
    _ ≤ L*(∑ c, (a c)^2) := mul_le_mul_of_nonneg_right hL hn
    _ ≤ L*E := mul_le_mul_of_nonneg_left hE hL0

/-- The actual profile conservation controls the total squared
thresholds. The coefficients are allowed to depend on the layer. -/
theorem threshold_profile_budget {C J : Type*} [Fintype C] [Fintype J]
    (nu : C → J → ℕ) (K : J → ℕ) (L : J → ℝ)
    (lam : C → ℝ) (B : ℝ) (hB : 0 ≤ B)
    (hL : ∀ j, 0 ≤ L j)
    (hnu : ∀ j, (∑ c, nu c j) ≤ K j)
    (hlam : ∀ c, (lam c)^2 ≤ B * ∑ j, (nu c j : ℝ)*L j) :
    (∑ c, (lam c)^2) ≤ B*∑ j, (K j : ℝ)*L j := by
  classical
  have hc (j : J) : (∑ c, (nu c j : ℝ)) ≤ (K j : ℝ) := by
    exact_mod_cast hnu j
  calc
    _ ≤ ∑ c, B * ∑ j, (nu c j : ℝ)*L j :=
      Finset.sum_le_sum (fun c _ => hlam c)
    _ = B * ∑ c, ∑ j, (nu c j : ℝ)*L j := by rw [Finset.mul_sum]
    _ = B * ∑ j, ∑ c, (nu c j : ℝ)*L j := by
      congr 1
      exact Finset.sum_comm
    _ = B * ∑ j, (∑ c, (nu c j : ℝ))*L j := by
      congr 1
      apply Finset.sum_congr rfl
      intro j _
      rw [Finset.sum_mul]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ hB
      exact Finset.sum_le_sum (fun j _ => mul_le_mul_of_nonneg_right (hc j) (hL j))

#print axioms weighted_record_cs
#print axioms threshold_profile_budget

end PTWeightedRecord

