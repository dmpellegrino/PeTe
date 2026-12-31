import RosWeightedY
open scoped ENNReal
open Finset
namespace RosWeighted
noncomputable section

/-- The exponents entering the dyadic block construction. -/
def alpha (p : ℝ) := 1/2-1/p

theorem alpha_pos {p : ℝ} (hp : 2 < p) : 0 < alpha p := by
  unfold alpha
  have h : 0 < p := by linarith
  apply sub_pos.mpr
  apply (div_lt_iff₀ h).2
  linarith

theorem alpha_identity {p : ℝ} (hp : 2 < p) :
    1/(p-1)-1 = -alpha p*(2*p/(p-1)) := by
  unfold alpha
  field_simp [show p ≠ 0 by linarith, show p-1 ≠ 0 by linarith]
  <;> ring

/-- A failed dyadic enlargement bounds its per-coordinate contribution. -/
theorem dyadic_cost {p l w : ℝ} (hp : 2 < p) (hl : 0 < l) (hw : 0 ≤ w)
    (hmax : 1 < (2*l)^alpha p*w) :
    l^(1/(p-1)-1) ≤ (2:ℝ)^(alpha p*(2*p/(p-1)))*w^(2*p/(p-1)) := by
  let r := 2*p/(p-1)
  have hr : 0 < r := div_pos (by linarith) (by linarith)
  have he := Real.rpow_le_rpow (by norm_num : (0:ℝ) ≤ 1) hmax.le hr.le
  rw [Real.one_rpow, Real.mul_rpow (Real.rpow_nonneg (by positivity : 0 ≤ 2*l) _) hw,
    ← Real.rpow_mul (by positivity : 0 ≤ 2*l), Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) hl.le] at he
  change 1 ≤ (2:ℝ)^(alpha p*r)*l^(alpha p*r)*w^r at he
  have hpos : 0 < l^(alpha p*r) := Real.rpow_pos_of_pos hl _
  rw [alpha_identity hp]
  change l^(-alpha p*r) ≤ (2:ℝ)^(alpha p*r)*w^r
  rw [show -alpha p*r = -(alpha p*r) by ring, Real.rpow_neg hl.le]
  change (l^(alpha p*r))⁻¹ ≤ (2:ℝ)^(alpha p*r)*w^r
  rw [← one_div]
  apply (div_le_iff₀ hpos).2
  convert he using 1 <;> ring

/-- Each list entry has exactly its designated second moment. -/
theorem list_entry_second {l w x : ℝ} (hl : 0 < l) :
    (Real.sqrt l*w*x)^2/l = w^2*x^2 := by
  rw [mul_pow, mul_pow, Real.sq_sqrt hl.le]
  field_simp <;> ring

/-- Each list entry fits within the p-moment budget. -/
theorem list_entry_p {p l w x : ℝ} (hp : 2 < p) (hl : 0 < l) (hw : 0 ≤ w)
    (hx : 0 ≤ x) (hfit : l^alpha p*w ≤ 1) :
    (Real.sqrt l*w*x)^p/l ≤ x^p := by
  have hp0 : 0 < p := by linarith
  have h := Real.rpow_le_rpow (mul_nonneg (Real.rpow_nonneg hl.le _) hw) hfit hp0.le
  rw [Real.one_rpow, Real.mul_rpow (Real.rpow_nonneg hl.le _) hw, ← Real.rpow_mul hl.le] at h
  have he : alpha p*p = p/2-1 := by unfold alpha; field_simp; ring
  rw [he] at h
  rw [Real.mul_rpow (mul_nonneg (Real.sqrt_nonneg _) hw) hx,
    Real.mul_rpow (Real.sqrt_nonneg _) hw, Real.sqrt_eq_rpow, ← Real.rpow_mul hl.le,
    show (1/2:ℝ)*p=p/2 by ring]
  have hpow : l^(p/2) = l^(p/2-1)*l := by
    rw [← Real.rpow_add_one hl.ne']
    congr 1
    ring
  rw [hpow]
  apply (div_le_iff₀ hl).2
  calc
    _ = (l^(p/2-1)*w^p)*x^p*l := by ring
    _ ≤ 1*x^p*l := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right h (Real.rpow_nonneg hx _)) hl.le
    _ = _ := by ring

#print axioms alpha_pos
#print axioms alpha_identity
#print axioms dyadic_cost
#print axioms list_entry_second
#print axioms list_entry_p
end
end RosWeighted
