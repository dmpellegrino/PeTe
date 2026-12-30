import StrongSupport
noncomputable section
namespace Helson
open Real
variable {κ x m a v e : ℝ}

theorem refined_power (hk : 1 < κ) (hu : κ ≤ 2) (hx : 0 < x) (hm : 0 ≤ m)
    (ha : a ≤ κ*(m^(1-1/κ)*x^(1/κ))+(1-κ)*m) :
    (κ-1)*(√x-√m)^2 ≤ x-a := by
  have hp : 0 < κ := by linarith
  let u := (2-κ)/κ
  let t := 2*(1-1/κ)
  have h1 : 0 ≤ u := div_nonneg (by linarith) hp.le
  have h2 : 0 ≤ t := by unfold t; have := (div_lt_one hp).mpr hk; linarith
  have he : u+t = 1 := by unfold u t; field_simp; ring
  have h := geom_mean_le_arith_mean2_weighted h1 h2 hx.le
    (mul_nonneg (sqrt_nonneg x) (sqrt_nonneg m)) he
  have hid : x^u * (√x*√m)^t = m^(1-1/κ)*x^(1/κ) := by
    rw [mul_rpow (sqrt_nonneg _) (sqrt_nonneg _),sqrt_eq_rpow,sqrt_eq_rpow,
      ← rpow_mul hx.le,← rpow_mul hm,← mul_assoc,← rpow_add hx,
      show u+1/2*t = 1/κ by unfold u t; field_simp; ring,
      show 1/2*t = 1-1/κ by unfold t; ring,mul_comm]
  rw [hid] at h
  have h3 := mul_le_mul_of_nonneg_left h hp.le
  rw [mul_add,← mul_assoc κ u,show κ*u = 2-κ by unfold u; field_simp,
    ← mul_assoc κ t,show κ*t = 2*(κ-1) by unfold t; field_simp] at h3
  rw [sub_sq,sq_sqrt hx.le,sq_sqrt hm]
  linarith

theorem high_log (hk : 1 < κ) (hu : κ ≤ 2) (hx : 4 < x) (hm : 0 ≤ m) (hm1 : m ≤ 1)
    (ha : a ≤ κ*(m^(1-1/κ)*x^(1/κ))+(1-κ)*m) :
    a * log x ≤ 4/(κ-1)*x := by
  have hp : 0 < κ := by linarith
  have h0 : 0 < x := by linarith
  have ht := sub_pos.mpr ((div_lt_one hp).mpr hk)
  have hx1 := rpow_pos_of_pos h0 (1/κ)
  have h1 := mul_le_of_le_one_left hx1.le (rpow_le_one hm hm1 ht.le)
  have h2 : a ≤ 2*x^(1/κ) := by
    linarith [mul_le_mul_of_nonneg_left h1 hp.le,mul_le_mul_of_nonneg_right hu hx1.le,
      mul_nonpos_of_nonpos_of_nonneg (by linarith : 1-κ ≤ 0) hm]
  have h := log_le_sub_one_of_pos (rpow_pos_of_pos h0 (1-1/κ))
  rw [log_rpow h0] at h
  have h3 := mul_le_mul_of_nonneg_left h hx1.le
  rw [mul_sub,← rpow_add h0,show 1/κ+(1-1/κ) = 1 by ring, rpow_one] at h3
  have h4 := mul_le_mul_of_nonneg_left h3 hp.le
  rw [show κ*(x^(1/κ)*((1-1/κ)*log x)) = (κ-1)*(x^(1/κ)*log x) by field_simp; ring] at h4
  apply (mul_le_mul_of_nonneg_right h2 (log_nonneg (by linarith))).trans
  rw [div_mul_eq_mul_div,le_div_iff₀ (by linarith : 0 < κ-1)]
  linarith [mul_le_mul_of_nonneg_right hu h0.le,mul_pos hp hx1]

#print axioms refined_power
#print axioms high_log

theorem low_entropy (hx : 0 ≤ x) (hx4 : x ≤ 4) (hm : 0 ≤ m) (hm1 : m ≤ 1) :
    x * log x - x + 1 ≤ 18*((√x-√m)^2+(1-m)) := by
  have h : x * log x - x + 1 ≤ (x-1)^2 := by
    rcases hx.eq_or_lt with he|he
    · rw [← he]; norm_num
    nlinarith [mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos he) hx]
  have hs : √x ≤ 2 := by nlinarith [sq_sqrt hx]
  have ht : m ≤ √m := by nlinarith [sq_sqrt hm,sqrt_nonneg m]
  have he : x-1 = (√x-1)*(√x+1) := by nlinarith [sq_sqrt hx]
  apply h.trans
  rw [he,mul_pow]
  have hu : (√x+1)^2 ≤ 9 := by nlinarith [sqrt_nonneg x]
  nlinarith [mul_le_mul_of_nonneg_left hu (sq_nonneg (√x-1)),
    sq_nonneg (√x-2*√m+1),sq_sqrt hm]

theorem cost_point (hk : 1 < κ) (hu : κ ≤ 2) (hx : 0 ≤ x) (hm : 0 ≤ m) (hm1 : m ≤ 1)
    (hv : 0 < v) (hv1 : v ≤ 1) (hlocal : x*v ≤ 1) (hax : a ≤ x)
    (ha : a ≤ κ*(m^(1-1/κ)*x^(1/κ))+(1-κ)*m) :
    (κ-1)/4 * (if 4 < x then x * max 0 (-log (x*v)) else 0) ≤
      -ent x v + a*log v + (x-1) + 18*((√x-√m)^2+(1-m)) +
      4/(κ-1)*(if 4 < x then x else 0) := by
  have hn := log_nonpos hv.le hv1
  have hpos := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hax) hn
  unfold ent
  by_cases he : x = 0
  · subst x
    norm_num
    linarith [sq_sqrt hm,mul_nonneg_of_nonpos_of_nonpos hax hn]
  have hp := hx.lt_of_ne (Ne.symm he)
  split_ifs with ht
  · have hl := neg_nonneg.mpr (log_nonpos (mul_pos hp hv).le hlocal)
    rw [max_eq_right hl]
    have hs : 2*√m ≤ √x := by nlinarith [sq_sqrt hm,sq_sqrt hx,sqrt_nonneg x,sqrt_nonneg m]
    have hg : x/4 ≤ (√x-√m)^2 := by
      nlinarith [sq_sqrt hx,mul_nonneg (sub_nonneg.mpr hs) (sqrt_nonneg x),sq_nonneg (√x-2*√m)]
    have hr := (mul_le_mul_of_nonneg_left hg (sub_nonneg.mpr hk.le)).trans (refined_power hk hu hp hm ha)
    have hd := mul_le_mul_of_nonneg_right hr hl
    rw [log_mul he hv.ne'] at hd ⊢
    linarith [high_log hk hu ht hm hm1 ha,sq_nonneg (√x-√m)]
  · rw [log_mul he hv.ne']
    linarith [low_entropy hx (le_of_not_gt ht) hm hm1]

#print axioms cost_point
end Helson
