import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

namespace APSS
noncomputable section

/-- No dimension-free constant can majorize a strictly larger power by
a smaller power on all integer dimensions at least two. -/
theorem sharp_power_bound_exponent {a b C : ℝ} (hC : 0 ≤ C)
    (H : ∀ n : ℕ, 2 ≤ n → (n : ℝ)^a ≤ C*(n : ℝ)^b) :
    a ≤ b := by
  by_contra! h
  have hd : 0 < a-b := sub_pos.mpr h
  obtain ⟨n,hn⟩ := exists_nat_gt (max 2 (C^(a-b)⁻¹))
  have hn2 : (2:ℝ) < n := (le_max_left _ _).trans_lt hn
  have hn0 : 0 < (n:ℝ) := by linarith
  have hn' : 2 ≤ n := by exact_mod_cast hn2.le
  have hc : C < (n:ℝ)^(a-b) := by
    have hh := Real.rpow_lt_rpow (Real.rpow_nonneg hC _)
      ((le_max_right _ _).trans_lt hn) hd
    rw [Real.rpow_inv_rpow hC hd.ne'] at hh
    exact hh
  rw [Real.rpow_sub hn0] at hc
  have H' := (lt_div_iff₀ (Real.rpow_pos_of_pos hn0 b)).mp hc
  exact (not_lt_of_ge (H n hn')) H'

/-- The diagonal and dense matrix tests force the precise critical exponent
in Theorem A, given the numerical inequalities from these tests. -/
theorem sharp_from_two_power_tests {u δ C D : ℝ}
    (hu : 0 < u) (hδ : 0 < δ) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (Hdiag : ∀ n : ℕ, 2 ≤ n → (n:ℝ)^(1/u) ≤ C*(n:ℝ)^δ)
    (Hdense : δ⁻¹ < 2 →
      ∀ n : ℕ, 2 ≤ n →
        (n:ℝ)^(δ+1/u) ≤ D*(n:ℝ)^(δ+1/2)) :
    max 2 δ⁻¹ ≤ u := by
  have huδ : 1/u ≤ δ := sharp_power_bound_exponent hC Hdiag
  have hδu : δ⁻¹ ≤ u := by
    have H := (div_le_iff₀ hu).mp huδ
    rw [← one_div]
    exact (div_le_iff₀ hδ).mpr (by linarith)
  apply max_le
  · by_cases h : δ⁻¹ < 2
    · have H := sharp_power_bound_exponent hD (Hdense h)
      have H' : 1/u ≤ (1:ℝ)/2 := by linarith
      have H'' := (div_le_iff₀ hu).mp H'
      linarith
    · exact (le_of_not_gt h).trans hδu
  · exact hδu

/-- Bernoulli's bound for the probability that all independent trials
miss, for the range of probabilities needed in the sparse example. -/
theorem sharp_bernoulli_bound (n : ℕ) {x : ℝ}
    (hx : 0 ≤ x) (hx1 : x ≤ 1) :
    1-(n:ℝ)*x ≤ (1-x)^n := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [Nat.cast_succ,pow_succ]
    have H := mul_le_mul_of_nonneg_right ih (sub_nonneg.mpr hx1)
    nlinarith [mul_nonneg (Nat.cast_nonneg n) (sq_nonneg x)]

/-- Hit probability 1/(2n) gives a universal lower bound 1/4
for exactly one hit. -/
theorem sharp_exactly_one_bound {n : ℕ} (hn : 0 < n) :
    (1:ℝ)/4 ≤ (n:ℝ)*(1/(2*(n:ℝ)))*(1-1/(2*(n:ℝ)))^(n-1) := by
  have hn0 : 0 < (n:ℝ) := by exact_mod_cast hn
  have hn1 : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  let x : ℝ := 1/(2*(n:ℝ))
  have hx : 0 ≤ x := by dsimp [x]; positivity
  have hx1 : x ≤ 1 := by
    dsimp [x]
    apply (div_le_iff₀ (by positivity : 0 < (2:ℝ)*n)).mpr
    linarith
  have H := sharp_bernoulli_bound (n-1) hx hx1
  have hkm : ((n-1:ℕ):ℝ) ≤ n := by exact_mod_cast Nat.sub_le n 1
  have hnx : (n:ℝ)*x = 1/2 := by
    dsimp [x]
    field_simp
  have hpow : (1:ℝ)/2 ≤ (1-x)^(n-1) := by
    linarith [mul_le_mul_of_nonneg_right hkm hx]
  change (1:ℝ)/4 ≤ (n:ℝ)*x*(1-x)^(n-1)
  rw [hnx]
  linarith

/-- The symmetric three-point law {−a,0,a}, with endpoint weights
1/(4n), has zero weighted mean. -/
theorem sharp_sparse_center {n : ℕ} (a : ℝ) :
    (1/(4*(n:ℝ)))*a+(1/(4*(n:ℝ)))*(-a)+
      (1-1/(2*(n:ℝ)))*0 = 0 := by ring

/-- For a=(2n)^(1/u), the u-power absolute weighted sum is one.
This is the scalar normalization. -/
theorem sharp_sparse_normalization {n : ℕ} {u : ℝ}
    (hn : 0 < n) (hu : 0 < u) :
    (1/(4*(n:ℝ)))*|(2*(n:ℝ))^(1/u)|^u +
      (1/(4*(n:ℝ)))*|-(2*(n:ℝ))^(1/u)|^u +
      (1-1/(2*(n:ℝ)))*|(0:ℝ)|^u = 1 := by
  have hn0 : 0 < (n:ℝ) := by exact_mod_cast hn
  have hbase : 0 ≤ (2:ℝ)*n := by positivity
  have ha : 0 ≤ ((2:ℝ)*n)^(1/u) := Real.rpow_nonneg hbase _
  rw [abs_of_nonneg ha,abs_neg,abs_of_nonneg ha,abs_zero,Real.zero_rpow hu.ne']
  simp_rw [← Real.rpow_mul hbase, one_div_mul_cancel hu.ne', Real.rpow_one]
  field_simp
  <;> ring

#print axioms sharp_power_bound_exponent
#print axioms sharp_from_two_power_tests
#print axioms sharp_bernoulli_bound
#print axioms sharp_exactly_one_bound
#print axioms sharp_sparse_center
#print axioms sharp_sparse_normalization

end
end APSS
