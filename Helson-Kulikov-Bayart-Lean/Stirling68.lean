import Kwapien67
noncomputable section
namespace Helson
open Real Stirling Filter Topology

theorem factorial_upper68 (n : ℕ) :
    log (n.factorial : ℝ) ≤ 1 + ((n:ℝ)+1/2)*log (n+1:ℝ) - n := by
  cases n with
  | zero => norm_num
  | succ k =>
    have h := log_stirlingSeq'_antitone (Nat.zero_le k)
    simp only [Function.comp_apply, log_stirlingSeq_formula] at h
    have hp : 0 < (k.succ : ℝ) := by positivity
    rw [log_mul (by norm_num) hp.ne',log_div hp.ne' (exp_pos _).ne',log_exp] at h
    norm_num [log_div] at h
    have hm := log_le_log hp (show (k.succ:ℝ) ≤ k.succ+1 by linarith)
    push_cast at hm ⊢
    nlinarith [mul_le_mul_of_nonneg_left hm (show 0 ≤ (k:ℝ)+1+1/2 by positivity)]

theorem gamma_upper68 {x : ℝ} (hx : 1/2 ≤ x) :
    log (Gamma (1+x)) ≤ 4 + (x+1/2)*log x - x := by
  let n := ⌊x⌋₊
  have xp : 0 < x := by linarith
  have h1 : (n:ℝ) ≤ x := Nat.floor_le xp.le
  have h2 : x < (n:ℝ)+1 := Nat.lt_floor_add_one x
  have hp : 0 < (n:ℝ)+1 := by positivity
  have h := convexOn_log_Gamma.2 (show (n:ℝ)+1 ∈ Set.Ioi (0:ℝ) from hp)
    (show (n:ℝ)+1+1 ∈ Set.Ioi (0:ℝ) from by change (0:ℝ) < _; positivity)
    (show 0 ≤ (n:ℝ)+1-x by linarith) (sub_nonneg.mpr h1)
    (by ring)
  simp only [smul_eq_mul,Function.comp_apply] at h
  rw [show ((n:ℝ)+1-x)*(n+1)+(x-n)*(n+1+1) = 1+x by ring,
    Real.Gamma_add_one hp.ne',Real.Gamma_nat_eq_factorial,
    log_mul hp.ne' (by positivity)] at h
  have hl := log_le_sub_one_of_pos (div_pos hp xp)
  rw [log_div hp.ne' xp.ne'] at hl
  have hb : (x+1/2)*(log ((n:ℝ)+1) - log x) ≤ 2 := by
    refine (mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ x+1/2)).trans ?_
    rw [div_sub_one xp.ne',← mul_div_assoc,div_le_iff₀ xp]
    nlinarith [mul_le_mul_of_nonneg_left h1 (show 0 ≤ x+1/2 by positivity)]
  linarith only [factorial_upper68 n,h,hb,h2]

theorem factorial_lower68 {m : ℕ} (hm : 0 < m) :
    ((m:ℝ)+1/2)*log m - m ≤ log (m.factorial : ℝ) := by
  have h : √π ≤ stirlingSeq m := by
    apply le_of_tendsto tendsto_stirlingSeq_sqrt_pi
    filter_upwards [eventually_ge_atTop m] with n hn
    have he := stirlingSeq'_antitone (show m-1 ≤ n-1 by omega)
    simp only [Function.comp_apply, Nat.succ_eq_add_one, Nat.sub_add_cancel hm, Nat.sub_add_cancel (hm.trans_le hn)] at he
    exact he
  have hp : 0 < (m:ℝ) := by positivity
  have hl := log_nonneg ((Real.one_le_sqrt.mpr (by linarith [pi_gt_three])).trans h)
  rw [log_stirlingSeq_formula,log_mul (by norm_num) hp.ne',log_div hp.ne'
    (exp_pos _).ne',log_exp] at hl
  linarith [log_nonneg (show (1:ℝ) ≤ 2 by norm_num)]

theorem stirling_ratio68 {m : ℕ} (hm : 0 < m) {a : ℝ} (ha : 1 ≤ a) (hu : a ≤ 2) :
    exp (-8) * (m:ℝ)^(-(a-1)/2) ≤
      (m.factorial:ℝ) / a^m / (Gamma (1+(m:ℝ)/a))^a := by
  have hm1 : (1:ℝ) ≤ m := by exact_mod_cast hm
  have mp : 0 < (m:ℝ) := by positivity
  have ap : 0 < a := by linarith
  have hx : 1/2 ≤ (m:ℝ)/a := (le_div_iff₀ ap).mpr (by linarith)
  have gp := Gamma_pos_of_pos (show 0 < 1+(m:ℝ)/a by positivity)
  rw [← log_le_log_iff (by positivity) (by positivity),
    log_mul (by positivity) (by positivity),log_exp,log_rpow mp,
    log_div (by positivity) (by positivity),log_rpow gp,
    log_div (by positivity) (by positivity),log_pow]
  have h := mul_le_mul_of_nonneg_left (gamma_upper68 hx) ap.le
  rw [log_div mp.ne' ap.ne'] at h
  have he : a * (4+((m:ℝ)/a+1/2)*(log m-log a)-m/a) =
      4*a + (m+a/2)*(log m-log a)-m := by field_simp; ring
  rw [he] at h
  linarith only [h,hu,factorial_lower68 hm,mul_nonneg ap.le (log_nonneg ha)]

#print axioms stirling_ratio68
end Helson
