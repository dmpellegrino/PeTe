import RosWeightedNearUpperDistortion
open scoped ENNReal
namespace RosWeighted
noncomputable section
theorem near_delta (r beta d e : ℝ) (hr : 0 < r) (hb : 0 < beta)
    (hd : (2:ℝ)^(1/r) < d) (he : 1 < e) :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ δ/beta < 1 ∧
      ((2+δ/beta)/(1-δ/beta))^(1/r) ≤ d ∧
      ((1+δ/beta)/(1-δ/beta))^(1/r) ≤ e := by
  have hd0 : 0 < d := (Real.rpow_pos_of_pos (by norm_num) _).trans hd
  have he0 : 0 < e := by linarith
  have hdp := Real.rpow_lt_rpow (Real.rpow_nonneg (by norm_num) _) hd hr
  rw [← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2),one_div_mul_cancel hr.ne',Real.rpow_one] at hdp
  have hep := Real.rpow_lt_rpow zero_le_one he hr
  rw [Real.one_rpow] at hep
  let u := min (1/2) (min ((d^r-2)/(2*(d^r+1))) ((e^r-1)/(2*(e^r+1))))
  have hu : 0 < u := by
    dsimp [u]
    exact lt_min (by norm_num) (lt_min (div_pos (sub_pos.mpr hdp) (by positivity)) (div_pos (sub_pos.mpr hep) (by positivity)))
  have hu2 : u ≤ 1/2 := min_le_left _ _
  let δ := min (1/2) (beta*u)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hδ1 : δ < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have hδu : δ/beta ≤ u := (div_le_iff₀ hb).2 (by rw [mul_comm]; exact min_le_right _ _)
  have hδβ : δ/beta < 1 := hδu.trans_lt (hu2.trans_lt (by norm_num))
  have hl : δ/beta ≤ (d^r-2)/(2*(d^r+1)) := hδu.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hm : δ/beta ≤ (e^r-1)/(2*(e^r+1)) := hδu.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hl' := (le_div_iff₀ (show 0 < 2*(d^r+1) by positivity)).1 hl
  have hm' := (le_div_iff₀ (show 0 < 2*(e^r+1) by positivity)).1 hm
  have hδ0 : 0 ≤ δ/beta := div_nonneg hδ.le hb.le
  have hxd : (2+δ/beta)/(1-δ/beta) ≤ d^r := (div_le_iff₀ (by linarith)).2 (by nlinarith)
  have hxe : (1+δ/beta)/(1-δ/beta) ≤ e^r := (div_le_iff₀ (by linarith)).2 (by nlinarith)
  refine ⟨δ,hδ,hδ1,hδβ,?_,?_⟩
  · have h := Real.rpow_le_rpow (div_nonneg (by positivity) (by linarith)) hxd (by positivity : 0 ≤ 1/r)
    rwa [← Real.rpow_mul hd0.le,mul_one_div_cancel hr.ne',Real.rpow_one] at h
  · have h := Real.rpow_le_rpow (div_nonneg (by positivity) (by linarith)) hxe (by positivity : 0 ≤ 1/r)
    rwa [← Real.rpow_mul he0.le,mul_one_div_cancel hr.ne',Real.rpow_one] at h
#print axioms near_delta
end
end RosWeighted
