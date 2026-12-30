import MarginalRemainder
noncomputable section
namespace Helson
open MeasureTheory Real Set MvPolynomial
variable {p κ : ℝ} {n : ℕ}

theorem weighted_point (hp : 1 < p) (hpk : p ≤ κ) (hu : κ ≤ 2)
    {x m a r : ℝ} {z : ℂ} (hz : ‖z‖ < 1) (hx : 0 ≤ x) (hm : 0 ≤ m) (hm1 : m ≤ 1)
    (hlocal : x*diskV p z ≤ 1) (hax : a ≤ x)
    (ha : a ≤ κ*(m^(1-1/κ)*x^(1/κ))+(1-κ)*m)
    (hr : 0 ≤ r) (hs : (κ-1)*r ≤ 2*(x-a)) :
    (p-1)/2 * (if x ≤ 4/(p-1) then radialDepth z * r else 0) ≤
      -ent x (diskV p z) + a*log (diskV p z) + (x-1) + 18*((√x-√m)^2+(1-m)) +
      4/(p-1)*(if 4 < x then x else 0) := by
  have he := sub_pos.mpr hp
  have hk := hp.trans_le hpk
  have hv := diskV_pos p hz
  have hv1 : diskV p z ≤ 1 := rpow_le_one (by nlinarith [norm_nonneg z])
    (by nlinarith [sq_nonneg ‖z‖]) (by linarith)
  split_ifs with ht ht4 ht4
  · have hlog : log (diskV p z) = -p * radialDepth z := by
      rw [diskV,Real.log_rpow (show 0 < 1-‖z‖^2 by nlinarith [norm_nonneg z]),depth_formula hz]
      ring
    have hx0 : 0 < x := by linarith
    have hb := mul_le_mul_of_nonneg_left ((log_le_sub_one_of_pos hx0).trans
      ((sub_le_self _ zero_le_one).trans ht)) hx
    have hd : 0 ≤ radialDepth z := le_max_left _ _
    have hw : (p-1)*r ≤ 2*(x-a) := (mul_le_mul_of_nonneg_right (by linarith : p-1 ≤ κ-1) hr).trans hs
    have hw' := mul_le_mul_of_nonneg_right hw hd
    have hw'' := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hp.le hd) (sub_nonneg.mpr hax)
    unfold ent
    rw [log_mul hx0.ne' hv.ne',hlog]
    linarith [sq_nonneg (√x-√m)]
  · have hd : 0 ≤ radialDepth z := le_max_left _ _
    have hw : (p-1)*r ≤ 2*(x-a) := (mul_le_mul_of_nonneg_right (by linarith : p-1 ≤ κ-1) hr).trans hs
    have hw' := mul_le_mul_of_nonneg_right hw hd
    have hw'' := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hp.le hd) (sub_nonneg.mpr hax)
    have hlog : log (diskV p z) = -p * radialDepth z := by
      rw [diskV,Real.log_rpow (show 0 < 1-‖z‖^2 by nlinarith [norm_nonneg z]),depth_formula hz]
      ring
    unfold ent
    by_cases h : x = 0
    · rw [show x * log (x * diskV p z) = 0 by rw [h,zero_mul],hlog]
      linarith [show x * p * radialDepth z = 0 by rw [h,zero_mul,zero_mul],low_entropy hx (not_lt.mp ht4) hm hm1,show x * log x = 0 by rw [h,zero_mul]]
    rw [log_mul h hv.ne',hlog]
    linarith [low_entropy hx (not_lt.mp ht4) hm hm1]
  · have h := cost_point hk hu hx hm hm1 hv hv1 hlocal hax ha
    rw [if_pos ht4,if_pos ht4] at h
    have h0 := mul_nonneg (show 0 ≤ (κ-1)/4 by linarith)
      (mul_nonneg hx (le_max_left (0:ℝ) (-log (x * diskV p z))))
    rw [mul_zero]
    exact (h0.trans h).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_left (by norm_num) he (sub_le_sub_right hpk 1)) hx))
  · exact False.elim (ht ((not_lt.mp ht4).trans ((le_div_iff₀ he).mpr (by linarith))))

theorem weighted_slice_integral (hp : 1 < p) (hpk : p ≤ κ) (hu : κ ≤ 2)
    (g : ℂ → ℝ) (mg : Measurable g) (hg : ∀ z, 0 ≤ g z)
    (ng : ∫ z, g z ∂bergman p = 1) (bg : ∃ M : ℝ, ∀ᵐ z ∂bergman p, g z ≤ M)
    (hs : √(g 0) ≤ ∫ z, √(g z) ∂bergman p)
    (hl : ∀ z : ℂ, ‖z‖ ≤ 1 → diskV p z * g z ≤ g 0)
    (A : ℂ → ℂ) (da : DifferentiableOn ℂ A (Metric.closedBall 0 1))
    (ha : (A 0).re = g 0) (hd : ∀ z, ‖z‖ ≤ 1 → (A z).re ≤ g z ∧
      (A z).re ≤ κ*((g 0)^(1-1/κ)*(g z)^(1/κ))+(1-κ)*g 0)
    (r : ℂ → ℝ) (hr : ∀ z, 0 ≤ r z)
    (hsr : ∀ z, ‖z‖ ≤ 1 → (κ-1)*r z ≤ 2*(g z - (A z).re)) :
    (p-1)/2 * ∫ z in {z | g z ≤ 4/(p-1)}, radialDepth z * r z ∂bergman p ≤ diskDeficit p g +
      (p/(p-1) + 36 + 16/(p-1))*(1-g 0) := by
  have hk := hp.trans_le hpk
  letI := bergman_probability hp
  let μ := bergman p
  let E := {z | 4 < g z}
  have me : MeasurableSet E := measurableSet_lt measurable_const mg
  have ig := (sqrt_density hp g mg hg ng).1
  have ie := ent_integrable mg hg bg (disk_log_integrable hp)
    ((disk_interior hp).mono fun _ hz => diskV_pos p hz)
  obtain ⟨ia,ea⟩ := log_support_mean hp A da
  obtain ⟨ih,eh⟩ := centered_hellinger hp g mg hg ng hs
  have hm : g 0 ≤ 1 := by
    linarith [integral_nonneg (μ := bergman p) (fun z => sq_nonneg (√(g z)-√(g 0)))]
  have ht := centered_tail hp g mg hg ng hs (le_refl 4)
  have i1 := ie.neg.add ia
  have i2 := ig.sub (integrable_const (1:ℝ))
  have i3 := (ih.add (integrable_const (1-g 0))).const_mul 18
  have i4 := (ig.indicator me).const_mul (4/(p-1))
  let T := fun z => radialDepth z * r z
  let S := {z | g z ≤ 4/(p-1)}
  have ms : MeasurableSet S := measurableSet_le mg measurable_const
  have ht0 : 0 ≤ᵐ[bergman p] (fun z => (p-1)/2 * S.indicator T z) :=
    Filter.Eventually.of_forall fun z => mul_nonneg (by linarith)
      (indicator_nonneg (fun u _ => mul_nonneg (le_max_left _ _) (hr u)) _)
  have h := integral_mono_of_nonneg ht0 (((i1.add i2).add i3).add i4) (by
    filter_upwards [disk_interior hp] with z hz
    have hv : diskV p z ≤ 1 := rpow_le_one (by nlinarith [norm_nonneg z])
      (by nlinarith [sq_nonneg ‖z‖]) (by linarith)
    have hgz : g z * diskV p z ≤ 1 := (mul_comm _ _).le.trans ((hl z hz.le).trans hm)
    simpa only [Pi.add_apply,Pi.neg_apply,Pi.sub_apply,T,E,S,Set.indicator,mem_setOf_eq] using
      weighted_point hp hpk hu hz (hg z) (hg 0) hm hgz (hd z hz.le).1 (hd z hz.le).2 (hr z) (hsr z hz.le))
  rw [integral_const_mul,integral_indicator ms,integral_add' _ i4,integral_add' _ i3,
    integral_add' i1 i2] at h
  · simp only [Pi.add_apply,Pi.neg_apply,Pi.sub_apply] at h
    rw [integral_add _ ia,integral_neg,ea,ha,integral_sub ig (integrable_const _),
      ng,integral_const,integral_const_mul,integral_add ih (integrable_const _),
      integral_const,integral_const_mul,integral_indicator me] at h
    simp only [Measure.real,measure_univ,ENNReal.toReal_one,one_smul] at h
    change (p-1)/2 * ∫ z in {z | g z ≤ 4/(p-1)}, radialDepth z * r z ∂bergman p ≤ _ at h
    have hc := mul_le_mul_of_nonneg_left ht (by have := sub_pos.mpr hp; positivity : 0 ≤ 4/(p-1))
    change (4/(p-1)) * (∫ z in E, g z ∂bergman p) ≤ _ at hc
    change _ ≤ -(∫ z, ent (g z) (diskV p z) ∂bergman p) - p/(p-1) + _
    rw [show 16/(p-1) = 4*(4/(p-1)) by ring]
    linarith only [h,hc,eh]
    exact ie.neg
  · exact i1.add i2
  · exact (i1.add i2).add i3

#print axioms weighted_slice_integral
end Helson
