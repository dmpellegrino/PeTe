import RosWeightedRankValue
open Finset
namespace RosWeighted

theorem geom_sum_uniform {x : ℝ} (hx : 0 ≤ x) (hx1 : x < 1) (n : ℕ) :
    ∑ i ∈ range n, x^i ≤ 1/(1-x) := by
  have h : 0 < 1-x := by linarith
  apply (le_div_iff₀ h).2
  have he : (∑ i ∈ range n, x^i)*(1-x) = 1-x^n := by
    induction n with
    | zero => simp
    | succ n hn => rw [sum_range_succ,add_mul,hn,pow_succ]; ring
  rw [he]
  exact sub_le_self _ (pow_nonneg hx _)

theorem dyadic_negative_sum (a : ℝ) (ha : 0 < a) (n : ℕ) :
    ∑ e ∈ range n, ((2:ℝ)^e)^(-a) ≤ 1/(1-(2:ℝ)^(-a)) := by
  have hq : (2:ℝ)^(-a) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have he (e : ℕ) : ((2:ℝ)^e)^(-a) = ((2:ℝ)^(-a))^e := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0:ℝ)≤2),
      mul_comm, Real.rpow_mul (by norm_num : (0:ℝ)≤2), Real.rpow_natCast]
  simp_rw [he]
  exact geom_sum_uniform (Real.rpow_nonneg (by norm_num) _) hq n

/-- A geometric prefix, in the form used when summing r <= b. -/
theorem dyadic_positive_prefix (a : ℝ) (ha : 0 < a) (n : ℕ) :
    ∑ e ∈ range (n+1), ((2:ℝ)^e)^a ≤ ((2:ℝ)^n)^a / (1-(2:ℝ)^(-a)) := by
  let x := (2:ℝ)^a
  have hx : 1 < x := Real.one_lt_rpow (by norm_num) ha
  have hxin : 0 < 1-x⁻¹ := by
    have h : x⁻¹ < 1 := (inv_lt_one₀ (by linarith)).mpr hx
    linarith
  have he (e : ℕ) : ((2:ℝ)^e)^a = x^e := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0:ℝ)≤2),
      mul_comm, Real.rpow_mul (by norm_num : (0:ℝ)≤2), Real.rpow_natCast]
  simp_rw [he]
  rw [Real.rpow_neg (by norm_num : (0:ℝ)≤2)]
  change (∑ e ∈ range (n+1), x^e) ≤ x^n/(1-x⁻¹)
  apply (le_div_iff₀ hxin).2
  have he' : ∑ e ∈ range (n+1), x^e = (x^(n+1)-1)/(x-1) := geom_sum_eq (ne_of_gt hx) _
  rw [he']
  have hx0 : x ≠ 0 := by linarith
  have hx1 : x-1 ≠ 0 := by linarith
  have hh : ((x^(n+1)-1)/(x-1))*(1-x⁻¹) = x^n-x⁻¹ := by
    rw [pow_succ]
    field_simp
    <;> ring
  rw [hh]
  exact sub_le_self _ (inv_nonneg.mpr (by linarith))

#print axioms dyadic_negative_sum
#print axioms dyadic_positive_prefix
end RosWeighted
