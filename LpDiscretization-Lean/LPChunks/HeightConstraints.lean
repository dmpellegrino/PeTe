import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

open scoped BigOperators

namespace PTHeight

/-- Rounding errors are summed over individual occurrences, even
when some anchor labels coincide. -/
theorem rounding_error_bound {O : Type*} [Fintype O]
    (c d B : O → ℝ) (u s : ℝ)
    (hu : 0 < u) (hs : 0 ≤ s) (hs1 : s ≤ 1)
    (hc : ∀ o, |c o-d o| ≤ u^3)
    (hB : ∀ o, |B o| ≤ s^2)
    (hcard : (Fintype.card O : ℝ) ≤ s^2/u^2) :
    |∑ o, (c o-d o)*B o| ≤ u := by
  have hs2 : s^2 ≤ 1 := by
    nlinarith only [hs1, hs, mul_nonneg (sub_nonneg.mpr hs1) hs]
  have hscale : (s^2/u^2)*(u^3*s^2) = u*s^4 := by
    field_simp [ne_of_gt hu]
    all_goals ring
  have hs4 : s^4 ≤ 1 := by
    have hm := mul_nonneg (sub_nonneg.mpr hs2) (sq_nonneg s)
    nlinarith only [hm, hs2]
  calc
    _ ≤ ∑ o, |(c o-d o)*B o| := by
      simpa only [Real.norm_eq_abs] using
        (norm_sum_le (Finset.univ : Finset O) (fun o => (c o-d o)*B o))
    _ ≤ ∑ _o : O, u^3*s^2 := by
      apply Finset.sum_le_sum
      intro o _
      rw [abs_mul]
      exact mul_le_mul (hc o) (hB o) (abs_nonneg _) (by positivity)
    _ = (Fintype.card O : ℝ)*(u^3*s^2) := by simp
    _ ≤ (s^2/u^2)*(u^3*s^2) := mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = u*s^4 := hscale
    _ ≤ u := by simpa using mul_le_mul_of_nonneg_left hs4 hu.le

/-- The discarded small entries cost at most u by the l1 coefficient
budget, with threshold u squared. -/
theorem truncation_error_bound {O : Type*} [Fintype O]
    (c B : O → ℝ) (u : ℝ) (hu : 0 < u)
    (hB : ∀ o, |B o| ≤ u^2)
    (hc : (∑ o, |c o|) ≤ 1/u) :
    |∑ o, c o*B o| ≤ u := by
  calc
    _ ≤ ∑ o, |c o*B o| := by
      simpa only [Real.norm_eq_abs] using
        (norm_sum_le (Finset.univ : Finset O) (fun o => c o*B o))
    _ ≤ ∑ o, u^2*|c o| := by
      apply Finset.sum_le_sum
      intro o _
      rw [abs_mul, mul_comm (u^2)]
      exact mul_le_mul_of_nonneg_left (hB o) (abs_nonneg _)
    _ = u^2*(∑ o, |c o|) := by rw [Finset.mul_sum]
    _ ≤ u^2*(1/u) := mul_le_mul_of_nonneg_left hc (sq_nonneg _)
    _ = u := by
      field_simp [ne_of_gt hu]
      all_goals ring

/-- The three errors in each stage consume at most 5u; this is
the slightly relaxed constant used in Section 5. -/
theorem stage_error_bound (analytic rounding truncation u : ℝ) (hu : 0 ≤ u)
    (ha : |analytic| ≤ 5*u/2) (hr : |rounding| ≤ u)
    (ht : |truncation| ≤ u) :
    |analytic+rounding+truncation| ≤ 5*u := by
  have h1 := abs_add_le analytic rounding
  have h2 := abs_add_le (analytic+rounding) truncation
  linarith only [hu, ha, hr, ht, h1, h2]

/-- Across d stages, the final row-radius remainder costs one
additional u, giving the uniform error in Section 5. -/
theorem accumulated_stage_error (f : ℕ → ℝ) (r u : ℝ) (d : ℕ)
    (hf : ∀ k < d, |f k| ≤ 5*u) (hr : |r| ≤ u) :
    |(∑ k ∈ Finset.range d, f k)+r| ≤ (5*(d : ℝ)+1)*u := by
  have hsum : |∑ k ∈ Finset.range d, f k| ≤ (d : ℝ)*(5*u) := by
    calc
      _ ≤ ∑ k ∈ Finset.range d, |f k| := by
        simpa only [Real.norm_eq_abs] using (norm_sum_le (Finset.range d) f)
      _ ≤ ∑ _k ∈ Finset.range d, 5*u :=
        Finset.sum_le_sum (fun k hk => hf k (Finset.mem_range.mp hk))
      _ = _ := by simp
  have h := abs_add_le (∑ k ∈ Finset.range d, f k) r
  linarith only [h, hsum, hr]

/-- The entropy bound and threshold choice give the desired
exponential contribution for each nonzero profile. -/
theorem height_profile_budget (N M C A lam : ℝ)
    (hM : 0 ≤ M) (hN : N ≤ M*Real.exp (C*A))
    (hlam : 16*(C+2)*A ≤ lam^2) :
    N*Real.exp (-lam^2/16) ≤ M*Real.exp (-2*A) := by
  calc
    _ ≤ (M*Real.exp (C*A))*Real.exp (-lam^2/16) :=
      mul_le_mul_of_nonneg_right hN (Real.exp_nonneg _)
    _ = M*Real.exp (C*A-lam^2/16) := by
      rw [mul_assoc, ← Real.exp_add]
      congr 1
      ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ hM
      apply Real.exp_le_exp.mpr
      linarith only [hlam]

#print axioms rounding_error_bound
#print axioms truncation_error_bound
#print axioms stage_error_bound
#print axioms accumulated_stage_error
#print axioms height_profile_budget

end PTHeight

