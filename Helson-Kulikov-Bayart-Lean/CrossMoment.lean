import CubicCut

noncomputable section
namespace Helson
open MeasureTheory Filter Set
open scoped Topology

def balanceWeight (q b x : ℝ) := (Real.log b - Real.log x - 1/(q+1)) * x^q

theorem balance_integrable {q b : ℝ} (hq : -1 < q) (hb : 0 < b) (hb' : b ≤ 1) :
    IntegrableOn (balanceWeight q b) (Ioc 0 b) := by
  let a := (q+1)/2
  have ha : 0 < a := by unfold a; linarith
  have hr (s : ℝ) (hs : -1 < s) : IntegrableOn (fun x : ℝ => x ^ s) (Ioc 0 b) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hb.le).mp
      (intervalIntegral.intervalIntegrable_rpow' hs)
  have hl : IntegrableOn (fun x => Real.log x * x ^ q) (Ioc 0 b) := by
    have hi := (hr (q + -a) (by unfold a; linarith)).div_const a
    apply hi.mono' (by apply Measurable.aestronglyMeasurable; fun_prop)
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    have ht := Real.log_le_rpow_div (inv_nonneg.mpr hx.1.le) ha
    rw [Real.log_inv, Real.inv_rpow hx.1.le, ← Real.rpow_neg hx.1.le] at ht
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonpos (Real.log_nonpos hx.1.le (hx.2.trans hb')),
      abs_of_nonneg (Real.rpow_nonneg hx.1.le _)]
    refine (mul_le_mul_of_nonneg_right ht (Real.rpow_nonneg hx.1.le q)).trans ?_
    rw [Real.rpow_add hx.1]
    exact le_of_eq (by ring)
  have hi := (((hr q hq).const_mul (Real.log b)).sub hl).sub ((hr q hq).const_mul (1/(q+1)))
  apply hi.congr
  filter_upwards with x
  simp only [Pi.sub_apply, balanceWeight, sub_mul]

theorem balance_zero {q b : ℝ} (hq : -1 < q) (hb : 0 < b) (hb' : b ≤ 1) :
    (∫ x in Ioc 0 b, balanceWeight q b x) = 0 := by
  let F := fun x : ℝ => (Real.log b * x^(q+1) - Real.log x * x^(q+1)) / (q+1)
  have hq' : 0 < q+1 := by linarith
  have hd (x : ℝ) (hx : x ∈ Ioo 0 b) : HasDerivAt F (balanceWeight q b x) x := by
    have hp := Real.hasDerivAt_rpow_const (x := x) (p := q+1) (Or.inl hx.1.ne')
    have hl := Real.hasDerivAt_log hx.1.ne'
    convert (((hp.const_mul (Real.log b)).sub (hl.mul hp)).div_const (q+1)) using 1
    rw [add_sub_cancel_right, Real.rpow_add_one hx.1.ne']
    unfold balanceWeight
    have := hx.1.ne'
    field_simp
    ring
  have hi := (intervalIntegrable_iff_integrableOn_Ioc_of_le hb.le).mpr
    (balance_integrable hq hb hb')
  have ht : Tendsto F (𝓝[>] 0) (𝓝 0) := by
    have hp := (Real.continuousAt_rpow_const 0 (q+1) (Or.inr hq'.le)).tendsto
    have hh := ((hp.mono_left nhdsWithin_le_nhds).const_mul (Real.log b)).sub
      (tendsto_log_mul_rpow_nhdsGT_zero hq')
    simpa [F, Real.zero_rpow hq'.ne'] using hh.div_const (q+1)
  have he : Tendsto F (𝓝[<] b) (𝓝 0) := by
    have hc : ContinuousAt F b := by unfold F; fun_prop (disch := positivity)
    simpa [F] using hc.continuousWithinAt (s := Iio b) |>.tendsto
  rw [← intervalIntegral.integral_of_le hb.le,
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto hb hd hi ht he, sub_zero]

#print axioms balance_integrable
#print axioms balance_zero
end Helson
