import Averaged62
noncomputable section
namespace Helson
open Real Filter Topology
open scoped ComplexConjugate

theorem power_deriv63 {p r : ℝ} (hk : 1 < r*p) {f : ℝ → ℂ} {v : ℂ}
    (hf : HasDerivAt f v p) :
    HasDerivAt (fun t => ‖f t‖^(r*t))
      (r*‖f p‖^(r*p)*Real.log ‖f p‖ + (r*p)*(powerDual (r*p) (f p)*v).re) p := by
  by_cases h : f p = 0
  · simp only [h,norm_zero,powerDual,mul_zero,map_zero,zero_mul,Complex.zero_re,log_zero,add_zero]
    rw [hasDerivAt_iff_tendsto_slope,tendsto_zero_iff_norm_tendsto_zero]
    have ht : ContinuousAt (fun t => ‖f t‖^(r*t-1)) p :=
      hf.continuousAt.norm.rpow (by fun_prop) (Or.inr (sub_pos.mpr hk))
    have h0 : Tendsto (fun t => ‖f t‖^(r*t-1)) (𝓝[≠] p) (𝓝 0) := by
      have ha := ht.tendsto.mono_left (nhdsWithin_le_nhds (s := {p}ᶜ))
      simpa only [h,norm_zero,Real.zero_rpow (sub_pos.mpr hk).ne'] using ha
    have he := (hasDerivAt_iff_tendsto_slope.mp hf).norm.mul h0
    rw [mul_zero] at he
    refine he.congr' ?_
    filter_upwards [mem_nhdsWithin_of_mem_nhds
      (show ∀ᶠ t in 𝓝 p, 0 < r*t from (show Continuous (fun t : ℝ => r*t) by fun_prop).continuousAt.eventually
        (lt_mem_nhds (by linarith : 0 < r*p)))] with t ht'
    change ‖slope f p t‖ * ‖f t‖^(r*t-1) = ‖slope (fun s => ‖f s‖^(r*s)) p t‖
    rw [slope_def_field,slope_def_module,h,norm_zero,Real.zero_rpow (by linarith : r*p ≠ 0),
      sub_zero,sub_zero,norm_smul,norm_inv,norm_div,Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
    have hh := Real.rpow_add_one' (norm_nonneg (f t))
      (show r*t-1+1 ≠ 0 by linarith [show 0 < r*t from ht'])
    rw [sub_add_cancel] at hh
    rw [hh]
    ring
  have hn := norm_pos_iff.mpr h
  have ha := hf.norm_sq.sqrt (pow_ne_zero 2 hn.ne')
  simp only [Real.sqrt_sq (norm_nonneg _)] at ha
  have hb : HasDerivAt (fun t : ℝ => r*t) r p := by simpa using (hasDerivAt_id' p).const_mul r
  convert ha.rpow hb hn using 1
  rw [real_inner_eq_re_inner ℂ,RCLike.inner_apply',powerDual,map_mul,Complex.conj_ofReal,
    mul_assoc _ (conj (f p)) v,Complex.re_ofReal_mul]
  change _ = 2*(conj (f p)*v).re / (2*‖f p‖)*(r*p)*‖f p‖^(r*p-1) + _
  rw [Real.rpow_sub hn (r*p) 2,Real.rpow_two,Real.rpow_sub hn (r*p) 1,Real.rpow_one]
  field_simp
  ring

#print axioms power_deriv63
end Helson
