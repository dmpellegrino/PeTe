import Scale68
noncomputable section
namespace Helson
open Real

theorem rounded69 {m : ℕ} (hm : 0 < m) {a : ℝ} (ha : 1 ≤ a) (hu : a ≤ 2) :
    let k := ⌈(m:ℝ)/a⌉₊
    exp (-10) * (m:ℝ)^(-(a-1)/2) ≤ (m.factorial:ℝ) / a^m / (k.factorial:ℝ)^((m:ℝ)/k) := by
  intro k
  have mp : 0 < (m:ℝ) := by positivity
  have ap : 0 < a := by linarith
  have h1 : (m:ℝ)/a ≤ k := Nat.le_ceil _
  have h2 : (k:ℝ) < m/a+1 := Nat.ceil_lt_add_one (by positivity)
  have kp := (div_pos mp ap).trans_le h1
  have km : k ≤ m := Nat.ceil_le.mpr (div_le_self mp.le ha)
  let b := (m:ℝ)/k
  have bp : 0 < b := div_pos mp kp
  have hb : 1 ≤ b := (le_div_iff₀ kp).mpr (by rw [one_mul]; exact_mod_cast km)
  have ba : b ≤ a := (div_le_iff₀ kp).mpr (by rw [mul_comm]; exact (div_le_iff₀ ap).mp h1)
  have h := stirling_ratio68 hm hb (ba.trans hu)
  have e : (m:ℝ)/b = k := by unfold b; field_simp
  rw [e,add_comm (1:ℝ),Gamma_nat_eq_factorial] at h
  have h3 : (k:ℝ)*a < m+a := by
    have z := mul_lt_mul_of_pos_right h2 ap
    rw [add_mul,div_mul_cancel₀ _ ap.ne',one_mul] at z
    exact z
  have h4 : (m:ℝ)*(log a - log b) ≤ 2 := by
    have z := log_le_sub_one_of_pos (div_pos ap bp)
    rw [log_div ap.ne' bp.ne'] at z
    refine (mul_le_mul_of_nonneg_left z mp.le).trans ?_
    rw [mul_sub,mul_one,show (m:ℝ)*(a/b) = k*a by unfold b; field_simp; ring]
    linarith
  have fp : 0 < (m.factorial:ℝ) := by exact_mod_cast m.factorial_pos
  have gp : 0 < (k.factorial:ℝ) := by exact_mod_cast k.factorial_pos
  have hl := log_nonneg (show (1:ℝ) ≤ m by exact_mod_cast hm)
  rw [← log_le_log_iff (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    log_exp,log_rpow mp,log_div (by positivity) (by positivity),log_div fp.ne'
      (by positivity),log_pow] at h ⊢
  change -10 + (-(a-1)/2) * log m ≤ log (m.factorial:ℝ) - m * log a - log ((k.factorial:ℝ)^b)
  linarith only [h,h4,mul_le_mul_of_nonneg_right ba hl]

#print axioms rounded69
end Helson
