import ReductionF
namespace TypicalBH
open Real Filter

private lemma logCeilF {x y : ℝ} (hy : 0 ≤ y) (h : x ≤ y) :
    log ((⌈exp x⌉₊ : ℕ) : ℝ) ≤ y + 1 := by
  have hp : 0 < ⌈exp x⌉₊ := Nat.ceil_pos.mpr (exp_pos _)
  rw [log_le_iff_le_exp (by positivity), exp_add]
  have h1 : 1 ≤ exp y := one_le_exp hy
  have h2 : 2 ≤ exp 1 := by linarith [add_one_le_exp 1]
  nlinarith [exp_le_exp.mpr h, Nat.ceil_lt_add_one (exp_pos x).le]

theorem entropyF {d : ℕ} (hd : 0 < d) {η : ℝ} (he : 0 < η) :
    ∀ᶠ m : ℕ in atTop, ∃ q : ℕ, 0 < q ∧
      ((⌈exp ((1-η)*heightF (d+1) m)⌉₊ : ℕ):ℝ)*2^m <
        ((q:ℝ)^d)^m * exp (-((m:ℝ)/log m)*log ((q:ℝ)^d)) ∧
      (q:ℝ)^2*(log m)^3 ≤ (m:ℝ) := by
  let δ := min (η/4) (1/8)
  have hp : 0 < δ := by unfold δ; positivity
  have hδ : δ ≤ 1/8 := min_le_right _ _
  have hη : 4*δ ≤ η := by linarith [show δ ≤ η/4 from min_le_left _ _]
  have hl : Tendsto (fun m : ℕ => log m) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_gt_atTop (1:ℕ), hl.eventually (eventually_ge_atTop 1),
    (hl.const_mul_atTop hp).eventually (eventually_gt_atTop 4),
    hl.eventually (Real.isLittleO_log_id_atTop.bound (show 0 < δ/3 by positivity))]
    with m hm hL h4 hlog
  let L := log m
  have hL0 : 0 < L := zero_lt_one.trans_le hL
  change 4 < δ * L at h4
  change ‖log L‖ ≤ δ/3 * ‖L‖ at hlog
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hL0] at hlog
  have hh := (le_abs_self _).trans hlog
  let q := ⌈exp ((1/2-δ)*L)⌉₊
  have hq : 0 < q := Nat.ceil_pos.mpr (exp_pos _)
  have hlo : (1/2-δ)*L ≤ log q := (le_log_iff_exp_le (by positivity)).mpr (Nat.le_ceil _)
  have hup : log q ≤ (1/2-δ)*L+1 :=
    logCeilF (mul_nonneg (by linarith) hL0.le) le_rfl
  have hu : log q ≤ L/2 := by linarith
  refine ⟨q,hq,?_,?_⟩
  · have hH : heightF (d+1) m = d/2*((m:ℝ)*L) := by unfold heightF L; push_cast; ring
    have hH0 : 0 ≤ heightF (d+1) m := by rw [hH]; positivity
    have hM := logCeilF (mul_nonneg (by linarith : 0 ≤ 1-4*δ) hH0)
      (mul_le_mul_of_nonneg_right (sub_le_sub_left hη 1) hH0)
    rw [hH] at hM
    have hc : 0 < ⌈exp ((1-η)*heightF (d+1) m)⌉₊ := Nat.ceil_pos.mpr (exp_pos _)
    rw [← log_lt_log_iff (by positivity) (by positivity), log_mul (by positivity) (by positivity),
      log_mul (by positivity) (by positivity), log_pow, log_pow, log_pow, log_exp, hH]
    have h1 : (1:ℝ) ≤ m := by exact_mod_cast hm.le
    have h2 : (1:ℝ) ≤ d := by exact_mod_cast hd
    have h3 : (m:ℝ) ≤ m*(d:ℝ) := le_mul_of_one_le_right (by positivity) h2
    have hr : (m:ℝ)/L*(d*log q) ≤ (m:ℝ)*d/2 := by
      refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hu
        (Nat.cast_nonneg d)) (by positivity : 0 ≤ (m:ℝ)/L)).trans_eq ?_
      field_simp
    change _ < _ + (-(↑m/L) * _)
    have lo := mul_le_mul_of_nonneg_left hlo (by positivity : 0 ≤ (m:ℝ)*d)
    have h5 := mul_lt_mul_of_pos_left h4 (by positivity : 0 < (m:ℝ)*d)
    have h6 := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2))
      (Nat.cast_nonneg m)
    linarith only [hM, h1, h3, hr, lo, h5, h6]
  · change (q:ℝ)^2*L^3 ≤ (m:ℝ)
    rw [← log_le_log_iff (by positivity) (by positivity), log_mul (by positivity) (by positivity),
      log_pow, log_pow]
    push_cast
    change 2*log q + 3*log L ≤ L
    linarith
#print axioms entropyF
end TypicalBH
