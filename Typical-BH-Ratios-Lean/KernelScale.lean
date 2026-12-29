import Height
namespace TypicalBH
open Filter Real Topology

private lemma errorSmallC {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, 28 + log (2*log m) ≤ ε / 4 * log m := by
  have h : Tendsto (fun m : ℕ => log m) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have h' : Tendsto (fun m : ℕ => √(2*log m)) atTop atTop :=
    tendsto_sqrt_atTop.comp (h.const_mul_atTop (by norm_num))
  filter_upwards [h.eventually (eventually_ge_atTop (224/ε)),
    h'.eventually (eventually_ge_atTop (32/ε))] with m hm ht
  have hp : 0 < 2*log m := by linarith [(show 0 < 224/ε by positivity)]
  have hs : 0 < √(2*log m) := by positivity
  have hh := log_le_sub_one_of_pos hs
  rw [log_sqrt hp.le] at hh
  have hb := mul_le_mul_of_nonneg_right ((div_le_iff₀ he).mp ht) hs.le
  rw [mul_assoc, mul_comm ε, ← mul_assoc, ← sq, sq_sqrt hp.le] at hb
  linarith [(div_le_iff₀ he).mp hm]

private lemma kernelEst {m n k : ℝ} (hm : 2 ≤ m) (hn : 2 ≤ n)
    (hl : 1 ≤ log m) (hk : n/(log m)^2 ≤ k) :
    log (2 / √(k * (m/(m+n)/(1-m/(m+n))^2))) ≤
      log (2*log m) - log (m+m^2/n)/2 := by
  have mp : 0 < m := by linarith
  have np : 0 < n := by linarith
  have lp : 0 < log m := by linarith
  have kp : 0 < k := lt_of_lt_of_le (by positivity) hk
  have h : m/(m+n)/(1-m/(m+n))^2 = (m+m^2/n)/n := by
    rw [show 1-m/(m+n)=n/(m+n) by field_simp; ring]
    field_simp
    ring
  rw [h, log_div (by norm_num) (by positivity), log_sqrt (by positivity),
    log_mul (by norm_num) lp.ne']
  have hb := log_le_log (by positivity) (mul_le_mul_of_nonneg_right hk
    (by positivity : 0 ≤ (m+m^2/n)/n))
  rw [show n/(log m)^2 * ((m+m^2/n)/n) = (m+m^2/n)/(log m)^2 by field_simp,
    log_div (by positivity) (by positivity), log_pow] at hb
  push_cast at hb
  linarith

theorem kernelScale {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, ∀ n : ℕ, (log m)^2 ≤ n → ∃ k : ℕ, 1 ≤ k ∧
    (4*((m:ℝ)+1)^2 * log m)^(2*k) *
      (2 / √(k * ((m:ℝ)/(m+n)/(1-(m:ℝ)/(m+n))^2)))^n ≤ exp (-(1-ε)*height m n) := by
  have h : Tendsto (fun m : ℕ => log m) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [h.eventually (eventually_ge_atTop 2), errorSmallC he, eventually_ge_atTop 2]
    with m hl herr hm
  intro n hn
  have hm' : (2:ℝ) ≤ m := by exact_mod_cast hm
  have hn' : (2:ℝ) ≤ n := by nlinarith
  have np : 0 < (n:ℝ) := by linarith
  have mp : 0 < (m:ℝ) := by linarith
  have lp : 0 < log m := by linarith
  let k := ⌈(n:ℝ)/(log m)^2⌉₊
  have hk : (n:ℝ)/(log m)^2 ≤ k := Nat.le_ceil _
  have kp : 0 < (k:ℝ) := lt_of_lt_of_le (by positivity) hk
  refine ⟨k, by exact_mod_cast (show 0 < k by exact_mod_cast kp), ?_⟩
  have hu : (k:ℝ)*log m ≤ 2*n := by
    have h1 : 1 ≤ (n:ℝ)/(log m)^2 := (one_le_div (by positivity)).mpr hn
    have h2 : (k:ℝ) ≤ 2*n/(log m)^2 := by
      rw [mul_div_assoc]; linarith [Nat.ceil_lt_add_one (by positivity : 0 ≤ (n:ℝ)/(log m)^2)]
    exact (mul_le_mul_of_nonneg_left (by nlinarith : log m ≤ (log m)^2) kp.le).trans
      ((le_div_iff₀ (by positivity)).mp h2)
  have ha : log (4*((m:ℝ)+1)^2 * log m) ≤ 7*log m := by
    have h1 := log_le_log (by positivity : 0 < (m:ℝ)+1) (by nlinarith : (m:ℝ)+1 ≤ (m:ℝ)^2)
    have h2 := log_le_log (by norm_num : (0:ℝ) < 4) (by nlinarith : (4:ℝ) ≤ (m:ℝ)^2)
    rw [log_pow] at h1 h2
    rw [log_mul (by positivity) lp.ne', log_mul (by norm_num) (by positivity), log_pow]
    push_cast at *
    linarith [log_le_sub_one_of_pos lp]
  have hp : 0 < 1-(m:ℝ)/(m+n) := sub_pos.mpr ((div_lt_one (by positivity)).mpr (by linarith))
  rw [← log_le_log_iff (by positivity) (exp_pos _), log_exp,
    log_mul (by positivity) (by positivity), log_pow, log_pow]
  push_cast
  have hb := kernelEst hm' hn' (by linarith) hk
  have hlog := log_le_log mp (show (m:ℝ) ≤ (m:ℝ)+(m:ℝ)^2/n from le_add_of_nonneg_right (by positivity))
  have hh : (n:ℝ)/4 * log m ≤ height m n := by
    unfold height
    exact mul_le_mul (by linarith) hlog lp.le (by linarith)
  unfold height at *
  linarith only [mul_le_mul_of_nonneg_left ha kp.le, hu, mul_le_mul_of_nonneg_left hb np.le,
    mul_le_mul_of_nonneg_left herr np.le, mul_le_mul_of_nonneg_left hh he.le, hlog, lp]

#print axioms kernelScale
end TypicalBH
