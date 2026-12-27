import RosParam

namespace RosUniform

noncomputable def C (q : ℝ) :=
  max (12 * (2 + 1 / (q-1))) ((max (Real.exp 2) (4 * (q+2))) ^ (q+1))

theorem pos (q : ℝ) (hq : 1 < q) : 0 < C q := by
  have ht := sub_pos.mpr hq
  exact lt_of_lt_of_le (by positivity : 0 < 12 * (2 + 1 / (q-1))) (le_max_left _ _)

theorem large {q d r : ℝ} (hq : 1 < q) (hd : 0 < d) (hr : 0 < r) :
    RosParam.coef q d r ≤ C q * (d / r^(q+1) + 1/r) := by
  calc
    _ = 12 * (2 + 1 / (q-1)) * (d / r^(q+1) + 1/r) := by
      unfold RosParam.coef
      rw [Real.rpow_add hr, Real.rpow_one]
      have ht := sub_pos.mpr hq
      field_simp
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)

theorem small {q d r : ℝ} (hq : 1 < q) (hd : 0 < d) (hr : 0 < r)
    (hs : r < max (Real.exp 2) (4 * (q+2))) :
    d ≤ C q * (d / r^(q+1) + 1/r) := by
  have h : r ^ (q+1) ≤ C q :=
    (Real.rpow_le_rpow hr.le hs.le (by linarith : 0 ≤ q+1)).trans (le_max_right _ _)
  calc
    d = r ^ (q+1) * (d / r^(q+1)) := by field_simp
    _ ≤ C q * (d / r^(q+1)) := mul_le_mul_of_nonneg_right h (by positivity)
    _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) (pos q hq).le

#print axioms large
#print axioms small
#print axioms pos
end RosUniform
