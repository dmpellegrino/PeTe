import Integrated61
noncomputable section
namespace Helson
open MeasureTheory Real

theorem weighted_ent62 {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {a f : X → ℝ} {v : ℝ} (hv : 0 < v) (ha : ∀ x, 0 ≤ a x) (hf : ∀ x, 0 ≤ f x)
    (hz : ∀ᵐ x ∂μ, a x = 0 → f x = 0) (ia : Integrable a μ) (ma : ∫ x, a x ∂μ = 1)
    (fi : Integrable f μ) (ie : Integrable (fun x => ent (f x) v) μ)
    (il : Integrable (fun x => f x * log (a x)) μ) :
    ent (∫ x, f x ∂μ) v ≤ (∫ x, ent (f x) v ∂μ) - ∫ x, f x * log (a x) ∂μ := by
  let b := ∫ x, f x ∂μ
  rw [← integral_sub ie il]
  rcases (show 0 ≤ b from integral_nonneg hf).eq_or_lt with h0|hb
  · have h := (integral_eq_zero_iff_of_nonneg hf fi).mp h0.symm
    have e : (fun x => ent (f x) v - f x * log (a x)) =ᵐ[μ] fun _ => (0:ℝ) := by
      filter_upwards [h] with x hx
      simp [hx,ent]
    change ent b v ≤ _
    rw [integral_congr_ae e,← h0]
    simp [ent]
  have h := (fi.mul_const (log (b*v)+1)).sub (ia.mul_const b)
  refine le_trans ?_ (integral_mono_ae h (ie.sub il) ?_)
  · simp only [Pi.sub_apply]
    rw [integral_sub (fi.mul_const _) (ia.mul_const _),integral_mul_const,integral_mul_const,ma]
    change ent b v ≤ b*(log (b*v)+1)-1*b
    unfold ent
    exact le_of_eq (by ring)
  filter_upwards [hz] with x hx
  change f x * (log (b*v)+1) - a x*b ≤ ent (f x) v - f x * log (a x)
  rcases (hf x).eq_or_lt with hfx|hfx
  · simp only [← hfx,ent,zero_mul]
    linarith [mul_nonneg (ha x) hb.le]
  have hax := (ha x).lt_of_ne (Ne.symm (mt hx hfx.ne'))
  have hprod := mul_pos hax hb
  have ht := mul_le_mul_of_nonneg_left
    (log_le_sub_one_of_pos (div_pos hprod hfx)) hfx.le
  rw [log_div hprod.ne' hfx.ne',log_mul hax.ne' hb.ne',
    mul_sub (f x) (a x*b/f x),mul_div_cancel₀ _ hfx.ne'] at ht
  rw [ent,log_mul hb.ne' hv.ne',log_mul hfx.ne' hv.ne']
  linarith

#print axioms weighted_ent62
end Helson
