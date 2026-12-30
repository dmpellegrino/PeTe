import LogCut
noncomputable section
namespace Helson
open Real

theorem heinz_side {κ a b : ℝ} (hk : 1 < κ) (hu : κ ≤ 2) (ha : 0 < a) (hb : 0 < b) :
    a * b^(κ-1) ≤ (2/κ-1)*a^κ + (1-(2/κ-1))*(a^(κ/2)*b^(κ/2)) := by
  have hp : 0 < κ := by linarith
  have ht : 0 ≤ 2/κ-1 := sub_nonneg.mpr ((le_div_iff₀ hp).mpr (by linarith))
  have hs : 0 ≤ 1-(2/κ-1) := by
    have h : 2/κ ≤ 2 := (div_le_iff₀ hp).mpr (by linarith)
    linarith
  refine le_trans ?_ (geom_mean_le_arith_mean2_weighted ht hs (by positivity) (by positivity)
    (by ring))
  rw [mul_rpow (by positivity) (by positivity),← rpow_mul ha.le,← rpow_mul ha.le,
    ← rpow_mul hb.le,← mul_assoc,← rpow_add ha,
    show κ*(2/κ-1)+κ/2*(1-(2/κ-1)) = 1 by field_simp; ring,
    show κ/2*(1-(2/κ-1)) = κ-1 by field_simp; ring,rpow_one]

def mazurFactor (κ a : ℝ) := a^(κ/2-1)

theorem mazur_sq {κ : ℝ} {a : ℝ} (ha : 0 ≤ a) :
    (mazurFactor κ a)^2 = a^(κ-2) := by
  rw [mazurFactor,← Real.rpow_two,← Real.rpow_mul ha]
  ring_nf

theorem mazur_size {κ : ℝ} (hk : 1 < κ) {a : ℝ} (ha : 0 ≤ a) :
    mazurFactor κ a * a = a^(κ/2) := by
  rw [mazurFactor,← rpow_add_one' ha (by linarith : κ/2-1+1 ≠ 0),sub_add_cancel]

theorem mazur_square {κ : ℝ} (hk : 1 < κ) {a : ℝ} (ha : 0 ≤ a) :
    (mazurFactor κ a * a)^2 = a^κ := by
  rw [mazur_size hk ha,← Real.rpow_two,← Real.rpow_mul ha,div_mul_cancel₀ _ (by norm_num)]

theorem mazur_gap {κ a b : ℝ} (hk : 1 < κ) (hu : κ ≤ 2) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (mazurFactor κ a - mazurFactor κ b)^2 * (a*b) ≤
      (2/κ-1)*(mazurFactor κ a * a - mazurFactor κ b * b)^2 := by
  have hp : 0 < κ := by linarith
  have ht : 0 ≤ 2/κ-1 := sub_nonneg.mpr ((le_div_iff₀ hp).mpr (by linarith))
  rcases ha.eq_or_lt with e|ha
  · rw [← e,zero_mul,mul_zero]
    positivity
  rcases hb.eq_or_lt with e|hb
  · rw [← e,mul_zero,mul_zero]
    positivity
  have h (x : ℝ) (hx : 0 < x) : x^(κ-1) = (mazurFactor κ x)^2*x := by
    rw [mazur_sq hx.le,← rpow_add_one hx.ne',show κ-2+1 = κ-1 by ring]
  have h1 := heinz_side hk hu ha hb
  have h2 := heinz_side hk hu hb ha
  rw [h b hb,← mazur_square hk ha.le,← mazur_size hk ha.le,← mazur_size hk hb.le] at h1
  rw [h a ha,← mazur_square hk hb.le,← mazur_size hk hb.le,← mazur_size hk ha.le] at h2
  linarith only [h1,h2]

#print axioms mazur_gap
end Helson
