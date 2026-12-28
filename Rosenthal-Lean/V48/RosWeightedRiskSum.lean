import RosWeightedIncidenceNumeric
open Finset
namespace RosWeighted

theorem half_geometric (n : ℕ) :
    (∑ i ∈ range n, (1/2 : ℝ)^i) = 2*(1-(1/2 : ℝ)^n) := by
  induction n with
  | zero => simp
  | succ n hn => rw [sum_range_succ, hn, pow_succ]; ring

/-- Sum the incidence failure probabilities over arbitrary finite windows.
For r >= r0 and h >= 1, rh >= r+h-1. -/
theorem incidence_risk_sum (r0 R H : ℕ) (hr0 : 1 ≤ r0)
    (c : ℝ) (hc : 0 ≤ c) (hlog : Real.log 2 ≤ c*Real.log (r0:ℝ)) :
    (∑ i ∈ range R, ∑ j ∈ range H,
      Real.exp (-c*((r0+i:ℕ):ℝ)*(j+1:ℕ)*Real.log ((r0+i:ℕ):ℝ))) ≤
      4*(1/2 : ℝ)^r0 := by
  have hpoint (i j : ℕ) :
      Real.exp (-c*((r0+i:ℕ):ℝ)*(j+1:ℕ)*Real.log ((r0+i:ℕ):ℝ)) ≤
        (1/2:ℝ)^(r0+i+j) := by
    have hr : (0:ℝ) < r0 := by exact_mod_cast (by omega : 0 < r0)
    have hl : Real.log 2 ≤ c*Real.log ((r0+i:ℕ):ℝ) :=
      hlog.trans (mul_le_mul_of_nonneg_left
        (Real.log_le_log hr (by exact_mod_cast Nat.le_add_right r0 i)) hc)
    have h2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    have hri : 1 ≤ ((r0+i:ℕ):ℝ) := by exact_mod_cast (by omega : 1 ≤ r0+i)
    have hj : (0:ℝ) ≤ j := Nat.cast_nonneg _
    have hmul : ((r0+i+j:ℕ):ℝ) ≤ ((r0+i:ℕ):ℝ)*(j+1:ℕ) := by
      push_cast at hri ⊢
      nlinarith [mul_nonneg (sub_nonneg.mpr hri) hj]
    have hm := mul_le_mul_of_nonneg_right hl (show 0 ≤ ((r0+i:ℕ):ℝ)*(j+1:ℕ) by positivity)
    have hm2 := mul_le_mul_of_nonneg_left hmul h2
    have hex : Real.exp (-Real.log 2 * (r0+i+j:ℕ)) = (1/2:ℝ)^(r0+i+j) := by
      rw [mul_comm, Real.exp_nat_mul, Real.exp_neg, Real.exp_log (by norm_num : (0:ℝ)<2)]
      norm_num
    rw [← hex]
    exact Real.exp_le_exp.mpr (by nlinarith only [hm,hm2])
  calc
    _ ≤ ∑ i ∈ range R, ∑ j ∈ range H, (1/2:ℝ)^(r0+i+j) :=
      sum_le_sum fun i _ => sum_le_sum fun j _ => hpoint i j
    _ = (1/2:ℝ)^r0 * ((∑ i ∈ range R, (1/2:ℝ)^i) * ∑ j ∈ range H, (1/2:ℝ)^j) := by
      simp_rw [pow_add, ← mul_sum, ← sum_mul]
      rw [← mul_sum]
      ring
    _ ≤ _ := by
      have hR : (∑ i ∈ range R, (1/2:ℝ)^i) ≤ 2 := by
        rw [half_geometric]; nlinarith [pow_nonneg (by norm_num : (0:ℝ) ≤ 1/2) R]
      have hH : (∑ j ∈ range H, (1/2:ℝ)^j) ≤ 2 := by
        rw [half_geometric]; nlinarith [pow_nonneg (by norm_num : (0:ℝ) ≤ 1/2) H]
      have h0 : 0 ≤ ∑ j ∈ range H, (1/2:ℝ)^j := by positivity
      have hprod := mul_le_mul hR hH h0 (by norm_num : (0:ℝ)≤2)
      calc
        _ ≤ (1/2:ℝ)^r0 * (2*2) := mul_le_mul_of_nonneg_left hprod (by positivity)
        _ = _ := by ring

#print axioms incidence_risk_sum
end RosWeighted
