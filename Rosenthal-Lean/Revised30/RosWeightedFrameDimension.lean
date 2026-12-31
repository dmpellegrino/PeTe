import RosWeightedSampleBudget
open Finset
namespace RosWeighted
noncomputable section
theorem frame_probability_budget (p c : ℝ) (hp : 2 < p) (hc : 0 < c) :
    ∃ A : ℝ, 0 < A ∧ ∀ k : ℕ, 0 < k → ∃ L : ℕ,
      (∃ e : ℕ, L = 2^e) ∧ 0 < L ∧ (L:ℝ) ≤ A*(k:ℝ)^(p/2) ∧
      Real.exp (-(L:ℝ)/4)+Real.exp (-(L:ℝ)/64)+Real.exp (-c*(L:ℝ)^(2/p)) ≤ 1/(2*(33:ℝ)^k) := by
  let b := max 12800 ((200/c)^(p/2))
  have hb : 12800 ≤ b := le_max_left _ _
  have hb0 : 0 < b := by linarith
  have hp0 : 0 < p := by linarith
  refine ⟨2*b,by positivity,?_⟩
  intro k hk
  have hk1 : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : 0 ≤ (k:ℝ) := Nat.cast_nonneg _
  have hkp : (k:ℝ) ≤ (k:ℝ)^(p/2) := by
    conv => lhs; rw [← Real.rpow_one (k:ℝ)]
    exact Real.rpow_le_rpow_of_exponent_le hk1 (by linarith)
  have hT : 1 ≤ b*(k:ℝ)^(p/2) := by nlinarith [mul_le_mul_of_nonneg_left hkp hb0.le]
  obtain ⟨e,he,he'⟩ := dyadic_ceiling hT
  let L : ℕ := 2^e
  have hL : 0 < L := by dsimp [L]; positivity
  have hLR : (L:ℝ) = (2:ℝ)^e := by simp [L]
  rw [← hLR] at he he'
  refine ⟨L,⟨e,rfl⟩,hL,by linarith,?_⟩
  have hLk : 12800*(k:ℝ) ≤ L := by
    exact (mul_le_mul hb hkp hk0 hb0.le).trans he
  have hLroot : (200/c)*(k:ℝ) ≤ (L:ℝ)^(2/p) := by
    have h := (mul_le_mul_of_nonneg_right (le_max_right (12800:ℝ) ((200/c)^(p/2))) (Real.rpow_nonneg hk0 _)).trans he
    have hh := Real.rpow_le_rpow (mul_nonneg (Real.rpow_nonneg (by positivity) _) (Real.rpow_nonneg hk0 _)) h (show 0 ≤ 2/p by positivity)
    rw [Real.mul_rpow (Real.rpow_nonneg (by positivity : 0 ≤ 200/c) _) (Real.rpow_nonneg hk0 _),
      ← Real.rpow_mul (by positivity : 0 ≤ 200/c),← Real.rpow_mul hk0,
      show p/2*(2/p)=1 by field_simp,Real.rpow_one,Real.rpow_one] at hh
    exact hh
  have hLc : 200*(k:ℝ) ≤ c*(L:ℝ)^(2/p) := by
    have h := mul_le_mul_of_nonneg_left hLroot hc.le
    rw [← mul_assoc, mul_div_cancel₀ (200:ℝ) hc.ne'] at h
    exact h
  have h₁ := Real.exp_le_exp.mpr (show -(L:ℝ)/4 ≤ -200*(k:ℝ) by linarith)
  have h₂ := Real.exp_le_exp.mpr (show -(L:ℝ)/64 ≤ -200*(k:ℝ) by linarith)
  have h₃ := Real.exp_le_exp.mpr (show -c*(L:ℝ)^(2/p) ≤ -200*(k:ℝ) by linarith)
  have h198 : (198:ℝ) ≤ Real.exp 200 := by linarith [Real.add_one_le_exp 200]
  have hExp : Real.exp (-200*(k:ℝ)) ≤ 1/(198:ℝ)^k := by
    rw [show -200*(k:ℝ) = -(200*(k:ℝ)) by ring,Real.exp_neg,mul_comm (200:ℝ),Real.exp_nat_mul,one_div]
    exact (inv_le_inv₀ (by positivity) (by positivity)).2 (pow_le_pow_left₀ (by norm_num) h198 k)
  have h6 : (6:ℝ) ≤ (6:ℝ)^k := by
    conv => lhs; rw [← pow_one (6:ℝ)]
    exact pow_le_pow_right₀ (by norm_num) hk
  have ht : 6*(33:ℝ)^k ≤ (198:ℝ)^k := by
    rw [show (198:ℝ) = 6*33 by norm_num,mul_pow]
    exact mul_le_mul_of_nonneg_right h6 (by positivity)
  have hsum : 3*(1/(198:ℝ)^k) ≤ 1/(2*(33:ℝ)^k) := by
    apply (le_div_iff₀ (by positivity : 0 < 2*(33:ℝ)^k)).2
    rw [mul_assoc,one_div,mul_comm ((198:ℝ)^k)⁻¹,← mul_assoc,← div_eq_mul_inv]
    exact (div_le_iff₀ (by positivity : 0 < (198:ℝ)^k)).2 (by nlinarith)
  linarith [h₁.trans hExp,h₂.trans hExp,h₃.trans hExp]
#print axioms frame_probability_budget
end
end RosWeighted
