import StripMass
noncomputable section
namespace Helson
open Real Set MeasureTheory

theorem strip_perimeter {M V P : ℝ → ℝ} {a b A : ℝ} (ha : 0 < a) (hab : a < b)
    (cm : ContinuousOn M (Icc a b)) (cv : ContinuousOn V (Icc a b))
    (dm : ∀ y ∈ Icc a b, HasDerivAt M (V y) y)
    (ip : IntervalIntegrable (fun y => P y/y) volume a b)
    (hA : 0 ≤ A) (hm : (∫ y in a..b, M y/y^2) = 4*π*A)
    (hs : ∀ y ∈ Ioo a b, ∀ z : ℝ, -1 ≤ z → z ≤ 1 →
      2*√(1-z^2) + z*V y ≤ P y) :
    2*√π*isoTarget A ≤ (∫ y in a..b, P y/y) + M a/a + M b/b := by
  obtain ⟨r,d,hr,hu,hd,ea,eb⟩ := strip_parameters ha hab
  have e₁ := (div_eq_iff hd.ne').mp ea
  have e₂ := (div_eq_iff hd.ne').mp eb
  have hb := ha.trans hab
  have h := strip_mass (r := r) (d := d) ha hab.le cm cv dm ip (by
    intro y hy
    apply hs y hy
    · linarith [mul_lt_mul_of_pos_right hy.2 hd]
    · linarith [mul_lt_mul_of_pos_right hy.1 hd])
  rw [hm, show stripSlope r/b-d = -1/b by field_simp; linarith,
    show stripSlope r/a-d = 1/a by field_simp; linarith] at h
  have h₀ := strip_bound hr hu hd hA
  rw [ea,eb] at h₀
  have hp := Real.sqrt_pos.mpr Real.pi_pos
  have ht := mul_le_mul_of_nonneg_left h₀ (show 0 ≤ 2*√π by positivity)
  rw [mul_add, ← mul_assoc (2*√π) (√π)⁻¹, mul_assoc 2 (√π) (√π)⁻¹,
    mul_inv_cancel₀ hp.ne',mul_one,
    show 2*√π*(2*√π*stripSlope r*A) = stripSlope r*(4*π*A) by
      linear_combination 4*stripSlope r*A*Real.sq_sqrt Real.pi_pos.le] at ht
  simp only [div_eq_mul_inv] at h ⊢
  linarith only [ht,h]

#print axioms strip_perimeter
end Helson
