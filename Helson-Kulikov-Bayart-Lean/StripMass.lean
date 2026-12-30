import StripSlice
noncomputable section
namespace Helson
open Real Set MeasureTheory intervalIntegral

theorem strip_mass {M V P : ℝ → ℝ} {a b r d : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (cm : ContinuousOn M (Icc a b)) (cv : ContinuousOn V (Icc a b))
    (dm : ∀ y ∈ Icc a b, HasDerivAt M (V y) y)
    (ip : IntervalIntegrable (fun y => P y/y) volume a b)
    (hs : ∀ y ∈ Ioo a b, 2*√(1-(stripSlope r-d*y)^2) + (stripSlope r-d*y)*V y ≤ P y) :
    2*(∫ y in a..b, stripWidth r d y) + stripSlope r*(∫ y in a..b, M y/y^2) +
      ((stripSlope r/b-d)*M b - (stripSlope r/a-d)*M a) ≤ ∫ y in a..b, P y/y := by
  let C := stripSlope r
  let F := fun y => (C/y-d)*M y
  let G := fun y => -(C*(M y/y^2)) + (C/y-d)*V y
  have hp (y : ℝ) (hy : y ∈ Icc a b) := ha.trans_le hy.1
  have df (y : ℝ) (hy : y ∈ uIcc a b) : HasDerivAt F (G y) y := by
    rw [uIcc_of_le hab] at hy
    have hn := (hp y hy).ne'
    have h := (((hasDerivAt_const y C).div (hasDerivAt_id' y) hn).sub_const d).mul (dm y hy)
    convert h using 1
    unfold G
    field_simp
  have iw : IntervalIntegrable (stripWidth r d) volume a b := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hab]
    unfold stripWidth
    exact ContinuousOn.div (by fun_prop) continuousOn_id (fun y hy => (hp y hy).ne')
  have im : IntervalIntegrable (fun y => M y/y^2) volume a b := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hab]
    exact cm.div (by fun_prop) (fun y hy => pow_ne_zero _ (hp y hy).ne')
  have ig : IntervalIntegrable G volume a b := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hab]
    unfold G
    have hn : ∀ y ∈ Icc a b, y ≠ 0 := fun y hy => (hp y hy).ne'
    fun_prop (disch := aesop)
  have i₁ := iw.const_mul (2:ℝ)
  have i₂ := im.const_mul C
  have h := integral_mono_on_of_le_Ioo hab ((i₁.add i₂).add ig) ip (by
    intro y hy
    have hpos := ha.trans hy.1
    change 2*stripWidth r d y + C*(M y/y^2) + G y ≤ P y/y
    unfold G stripWidth C
    convert div_le_div_of_nonneg_right (hs y hy) hpos.le using 1
    field_simp
    ring)
  rw [intervalIntegral.integral_add (i₁.add i₂) ig, intervalIntegral.integral_add i₁ i₂,
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,
    integral_eq_sub_of_hasDerivAt df ig] at h
  exact h

#print axioms strip_mass
end Helson
