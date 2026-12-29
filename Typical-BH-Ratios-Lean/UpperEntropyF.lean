import ReductionF
namespace TypicalBH
open Real Filter Topology
theorem upperEntropyF {d : ℕ} (hd : 0 < d) {x ε : ℝ} (hx : 1 < x) (he : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, ∃ r : ℝ, 0 < r ∧ r < 1 ∧
      (((⌈2*π/r⌉₊+1)^(m*d) : ℕ):ℝ) *
        exp (-(((1-r^2)^(m*d)*x*√(heightF (d+1) m))^2)) ≤ ε := by
  let y := (1+x)/2
  have hy : 1 < y := by unfold y; linarith
  have hyx : y < x := by unfold y; linarith
  let δ := (y^2-1)/6
  have hp : 0 < δ := by unfold δ; nlinarith
  have hl : Tendsto (fun m : ℕ => log m) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have ht : Tendsto (fun m : ℕ => d * exp (-(2*δ*log m))) atTop (𝓝 0) := by
    simpa using (tendsto_exp_atBot.comp
      (tendsto_neg_atTop_atBot.comp (hl.const_mul_atTop (by positivity : 0 < 2*δ)))).const_mul (d:ℝ)
  have hu := (heightLimitF (show 2 ≤ d+1 by omega)).const_mul_atTop
    (show 0 < 2*δ by positivity)
  filter_upwards [eventually_gt_atTop (1:ℕ), (hl.const_mul_atTop hp).eventually
      (eventually_ge_atTop (log 10)), ht.eventually (gt_mem_nhds
      (show 0 < (x-y)/x by exact div_pos (sub_pos.mpr hyx) (by linarith))),
      hu.eventually (eventually_ge_atTop (-log ε))] with m hm h10 ht' hu'
  let L := log m
  let r := exp (-((1/2+δ)*L))
  have hL : 0 < L := log_pos (by exact_mod_cast hm)
  have hr : 0 < r := exp_pos _
  have hr1 : r < 1 := exp_lt_one_iff.mpr (neg_neg_of_pos (by positivity))
  refine ⟨r,hr,hr1,?_⟩
  let N := ⌈2*π/r⌉₊+1
  have hN : 0 < (N:ℝ) := by unfold N; positivity
  have hlog : log N ≤ (1/2+2*δ)*L := by
    have h : (N:ℝ) ≤ 10 / r := by
      unfold N
      push_cast
      have hc := Nat.ceil_lt_add_one (show 0 ≤ 2*π/r by positivity)
      have h2 : 2*π/r + 2 ≤ 10/r := by
        rw [← le_sub_iff_add_le, div_sub' hr.ne', div_le_div_iff_of_pos_right hr]
        linarith [pi_le_four]
      linarith
    refine (log_le_log hN h).trans ?_
    rw [log_div (by norm_num) hr.ne']
    change log 10 ≤ δ*L at h10
    unfold r
    rw [log_exp]
    linarith
  have hmul : (m:ℝ)*d*r^2 = d * exp (-(2*δ*log m)) := by
    have em : exp L = m := exp_log (by positivity)
    calc
      _ = exp L * d * r^2 := by rw [em]
      _ = _ := by
        unfold r L
        rw [← exp_nat_mul, mul_comm (exp _), mul_assoc, ← exp_add]
        push_cast
        ring_nf
  have hlow : y ≤ (1-r^2)^(m*d)*x := by
    have hb := one_add_mul_le_pow (show -2 ≤ -(r^2) by nlinarith) (m*d)
    rw [← sub_eq_add_neg, Nat.cast_mul, mul_neg, hmul] at hb
    have h1 := (lt_div_iff₀ (by linarith : 0 < x)).mp ht'
    nlinarith [mul_le_mul_of_nonneg_right hb (show 0 ≤ x by linarith)]
  have hH : heightF (d+1) m = d/2*((m:ℝ)*L) := by unfold heightF L; push_cast; ring
  have hH0 : 0 ≤ heightF (d+1) m := by rw [hH]; positivity
  have hb : log (((N^(m*d):ℕ):ℝ)) ≤ (1+4*δ)*heightF (d+1) m := by
    rw [Nat.cast_pow, log_pow, Nat.cast_mul, hH]
    refine (mul_le_mul_of_nonneg_left hlog (by positivity : 0 ≤ (m:ℝ)*d)).trans_eq ?_
    ring
  have hv := mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by linarith : 0 ≤ y) hlow 2) hH0
  have hc : y^2 = 1+6*δ := by unfold δ; ring
  rw [hc] at hv
  rw [← log_le_log_iff (by positivity) he, log_mul (by positivity) (by positivity), log_exp,
    mul_pow, sq_sqrt hH0]
  change -log ε ≤ 2*δ*heightF (d+1) m at hu'
  change log (((N^(m*d):ℕ):ℝ)) + _ ≤ _
  linarith only [hu', hb, hv]
#print axioms upperEntropyF
end TypicalBH
