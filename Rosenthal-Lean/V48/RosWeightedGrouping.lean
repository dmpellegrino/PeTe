import RosWeightedSampleBudget
open Finset
namespace RosWeighted
noncomputable section

/-- Grouping m coordinates into lists of length l with one possible padded
last list costs at most the full-list contribution plus one list. -/
theorem grouping_cost {r : ℝ} {m l : ℕ} (hl : 0 < l) :
    (⌈(m:ℝ)/l⌉₊:ℝ)*(l:ℝ)^r ≤ (m:ℝ)*(l:ℝ)^(r-1)+(l:ℝ)^r := by
  have h0 : 0 < (l:ℝ) := Nat.cast_pos.mpr hl
  have hh := (Nat.ceil_lt_add_one (div_nonneg (Nat.cast_nonneg m) h0.le)).le
  have h := mul_le_mul_of_nonneg_right hh (Real.rpow_nonneg h0.le r)
  rw [add_mul, one_mul] at h
  have he : (m:ℝ)/l*(l:ℝ)^r = (m:ℝ)*(l:ℝ)^(r-1) := by
    rw [Real.rpow_sub h0, Real.rpow_one]
    ring
  rwa [he] at h

/-- The padding cost over all dyadic levels is O(n^r), r>0.
This uses the geometric-sum argument of the original partition proof. -/
theorem dyadic_padding {r : ℝ} (hr : 0 < r) {n : ℕ} (hn : 0 < n) :
    ∑ e ∈ range (Nat.log 2 n+1), ((2:ℝ)^e)^r ≤
      (n:ℝ)^r*((2:ℝ)^r/((2:ℝ)^r-1)) := by
  let a := (2:ℝ)^r
  have ha : 1 < a := Real.one_lt_rpow (by norm_num) hr
  have he (e : ℕ) : ((2:ℝ)^e)^r = a^e := by
    unfold a
    rw [← Real.rpow_natCast_mul (by norm_num), mul_comm, Real.rpow_mul_natCast (by norm_num)]
  have hlog : (2:ℝ)^(Nat.log 2 n) ≤ n := by exact_mod_cast Nat.pow_log_le_self 2 hn.ne'
  have hlast : a^(Nat.log 2 n) ≤ (n:ℝ)^r := by
    rw [← he]
    exact Real.rpow_le_rpow (by positivity) hlog hr.le
  simp_rw [he]
  change ∑ e ∈ range (Nat.log 2 n+1), a^e ≤ (n:ℝ)^r*(a/(a-1))
  rw [geom_sum_eq ha.ne', pow_succ, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right
    ((sub_le_self _ zero_le_one).trans (mul_le_mul_of_nonneg_right hlast (by linarith)))
    (sub_nonneg.mpr ha.le)

/-- At the largest dyadic level, the total number of coordinates is at
most twice the length. Its contribution is at most two full lists. -/
theorem largest_group_cost {r : ℝ} {m n l : ℕ} (hl : 0 < l) (hm : m ≤ n) (hn : n < 2*l) :
    (⌈(m:ℝ)/l⌉₊:ℝ)*(l:ℝ)^r ≤ 2*(l:ℝ)^r := by
  have hlt : (m:ℝ)/l ≤ 2 := by
    apply (div_le_iff₀ (Nat.cast_pos.mpr hl)).2
    exact_mod_cast (show m ≤ 2*l by omega)
  have hc : ⌈(m:ℝ)/l⌉₊ ≤ 2 := Nat.ceil_le.mpr (by exact_mod_cast hlt)
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (Real.rpow_nonneg (Nat.cast_nonneg _) _)

#print axioms grouping_cost
#print axioms dyadic_padding
#print axioms largest_group_cost
end
end RosWeighted
