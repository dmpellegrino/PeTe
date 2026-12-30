import StripRectangle
noncomputable section
namespace Helson
open Real Set MeasureTheory intervalIntegral

theorem strip_trace {M V P : ℝ → ℝ} {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (cm : Continuous M) (cv : Continuous V) (cp : Continuous P)
    (dm : ∀ y, HasDerivAt M (V y) y) (hp : ∀ y, |V y| ≤ P y) :
    |M b/b - M a/a + ∫ y in a..b, M y/y^2| ≤ ∫ y in a..b, P y/y := by
  have hn (y : ℝ) (hy : y ∈ uIcc a b) : y ≠ 0 := by
    rw [uIcc_of_le hab] at hy
    exact (ha.trans_le hy.1).ne'
  have df (y : ℝ) (hy : y ∈ uIcc a b) :
      HasDerivAt (fun s => M s/s) (V y/y - M y/y^2) y := by
    have h := hn y hy
    convert (dm y).div (hasDerivAt_id' y) h using 1
    field_simp
    ring
  have iv : IntervalIntegrable (fun y => V y/y) volume a b :=
    (cv.continuousOn.div continuousOn_id hn).intervalIntegrable
  have ip : IntervalIntegrable (fun y => P y/y) volume a b :=
    (cp.continuousOn.div continuousOn_id hn).intervalIntegrable
  have im : IntervalIntegrable (fun y => M y/y^2) volume a b :=
    (cm.continuousOn.div (continuous_id.pow 2).continuousOn
      (fun y hy => pow_ne_zero _ (hn y hy))).intervalIntegrable
  have he := integral_eq_sub_of_hasDerivAt df (iv.sub im)
  rw [intervalIntegral.integral_sub iv im] at he
  rw [← he, sub_add_cancel,abs_le]
  constructor
  · rw [← intervalIntegral.integral_neg]
    apply integral_mono_on hab ip.neg iv
    intro y hy
    change -(P y/y) ≤ V y/y
    rw [← neg_div]
    exact div_le_div_of_nonneg_right (abs_le.mp (hp y)).1 (ha.trans_le hy.1).le
  · exact integral_mono_on hab iv ip (fun y hy =>
      div_le_div_of_nonneg_right (abs_le.mp (hp y)).2 (ha.trans_le hy.1).le)

#print axioms strip_trace
end Helson
