import RosEuclid
namespace RosBudget

noncomputable def rate (p : ℝ) (b : ℕ) := (1/192:ℝ)*(b:ℝ)^(1-p/2)

theorem rate_bounds {p : ℝ} {b : ℕ} (hp : 2 < p) (hb : 0 < b) :
    0 < rate p b ∧ rate p b ≤ 1/192 := by
  have hb1 : (1:ℝ) ≤ b := by exact_mod_cast hb
  unfold rate
  refine ⟨by positivity, ?_⟩
  exact mul_le_of_le_one_right (by norm_num)
    (Real.rpow_le_one_of_one_le_of_nonpos hb1 (by linarith))

theorem budget {p : ℝ} {b A N k : ℕ} (hb : 0 < b) (hk : k ≤ A^b)
    (hn : 192*(2*(A:ℝ)+1)*(b:ℝ)^(p/2) ≤ N) :
    (k:ℝ)*2 * Real.exp (-(N*rate p b)) < 1 := by
  have hb0 : 0 < (b:ℝ) := by positivity
  have hrate : (b:ℝ)*(2*(A:ℝ)+1) ≤ N*rate p b := by
    unfold rate
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right hn (by positivity))
    have e : (b:ℝ)^(p/2) * (b:ℝ)^(1-p/2) = b := by
      rw [← Real.rpow_add hb0, add_sub_cancel, Real.rpow_one]
    calc
      _ = (2*(A:ℝ)+1) * ((b:ℝ)^(p/2) * (b:ℝ)^(1-p/2)) := by rw [e, mul_comm]
      _ = _ := by ring
  rw [Real.exp_neg, mul_inv_lt_iff₀ (Real.exp_pos _), one_mul]
  refine lt_of_lt_of_le ?_ (Real.exp_le_exp.mpr hrate)
  rw [Real.exp_nat_mul]
  have hk' : (k:ℝ) ≤ (A:ℝ)^b := by exact_mod_cast hk
  have h2 : (2:ℝ) ≤ (2:ℝ)^b := by
    simpa using pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (show 1 ≤ b from hb)
  have hA : 2*(A:ℝ) < Real.exp (2*A+1) :=
    lt_of_lt_of_le (by linarith : 2*(A:ℝ) < 2*A+1+1) (Real.add_one_le_exp _)
  calc
    (k:ℝ)*2 ≤ (A:ℝ)^b * (2:ℝ)^b := mul_le_mul hk' h2 (by norm_num) (by positivity)
    _ = (2*(A:ℝ))^b := by rw [mul_pow, mul_comm]
    _ < _ := pow_lt_pow_left₀ hA (by positivity) hb.ne'

theorem ceil_bound {p : ℝ} {b A : ℕ} (hp : 2 < p) (hb : 0 < b) :
    let N := ⌈192*(2*(A:ℝ)+1)*(b:ℝ)^(p/2)⌉₊
    0 < N ∧ (N:ℝ) ≤ (192*(2*(A:ℝ)+1)+1)*(b:ℝ)^(p/2) := by
  have hb1 : (1:ℝ) ≤ b := by exact_mod_cast hb
  have hpow : 1 ≤ (b:ℝ)^(p/2) := Real.one_le_rpow hb1 (by linarith)
  dsimp only
  refine ⟨Nat.ceil_pos.mpr (by positivity), ?_⟩
  rw [add_mul (192*(2*(A:ℝ)+1)) 1, one_mul]
  exact (Nat.ceil_lt_add_one (by positivity)).le.trans (add_le_add le_rfl hpow)

#print axioms budget
#print axioms rate_bounds
#print axioms ceil_bound
end RosBudget
