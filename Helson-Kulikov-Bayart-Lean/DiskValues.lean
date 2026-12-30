import LogWeight
import CubicCut

noncomputable section
namespace Helson
open MeasureTheory Set
open scoped Real

theorem disk_flip (f : ℝ → ℝ) (mf : Measurable f) :
    (∫ z, f (1-‖z‖^2) ∂diskArea) = π * ∫ u in Ioc (0:ℝ) 1, f u := by
  have hm : Measurable (fun u : ℝ => f (1-u)) := mf.comp (by fun_prop)
  rw [← integral_map (by fun_prop : AEMeasurable (fun z : ℂ => ‖z‖^2) diskArea)
    hm.aestronglyMeasurable, disk_radius, integral_smul_measure,
    smul_eq_mul, ENNReal.toReal_ofReal Real.pi_pos.le, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_comp_sub_left f 1,
    sub_self, sub_zero, intervalIntegral.integral_of_le zero_le_one]

theorem unit_log_rpow {a : ℝ} (ha : 0 < a) :
    (∫ u in Ioc (0:ℝ) 1, a*u^(a-1) * Real.log (u^a)) = -1 := by
  let s := Ioc (0:ℝ) 1
  have hd : ∀ u ∈ s, HasDerivWithinAt (fun x : ℝ => x^a) (a*u^(a-1)) s u :=
    fun u hu => (Real.hasDerivAt_rpow_const (Or.inl hu.1.ne')).hasDerivWithinAt
  have hi : InjOn (fun u : ℝ => u^a) s :=
    StrictMonoOn.injOn fun _ hx _ _ hxy => Real.rpow_lt_rpow hx.1.le hxy ha
  have he : (fun u : ℝ => u^a) '' s = s := by
    ext x
    constructor
    · rintro ⟨u,hu,rfl⟩
      exact ⟨Real.rpow_pos_of_pos hu.1 _, Real.rpow_le_one hu.1.le hu.2 ha.le⟩
    · intro hx
      refine ⟨x^(1/a), ⟨Real.rpow_pos_of_pos hx.1 _,
        Real.rpow_le_one hx.1.le hx.2 (by positivity)⟩, ?_⟩
      dsimp only
      rw [← Real.rpow_mul hx.1.le, one_div_mul_cancel ha.ne', Real.rpow_one]
  have hh := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioc hd hi Real.log
  rw [he] at hh
  calc
    _ = ∫ u in s, |a*u^(a-1)| • Real.log (u^a) := by
      apply setIntegral_congr_fun measurableSet_Ioc
      intro u hu
      dsimp only
      rw [smul_eq_mul, abs_of_nonneg (mul_nonneg ha.le (Real.rpow_nonneg hu.1.le _))]
    _ = ∫ u in s, Real.log u := hh.symm
    _ = _ := by
      unfold s
      rw [← intervalIntegral.integral_of_le zero_le_one, integral_log]
      simp

theorem disk_log_value {p : ℝ} (hp : 1 < p) :
    (∫ z, Real.log (diskV p z) ∂bergman p) = -(p/(p-1)) := by
  have ha := sub_pos.mpr hp
  let f := fun u : ℝ => (p-1)/π * u^(p-2) * Real.log (u^p)
  have mf : Measurable f := by unfold f; fun_prop
  have m : Measurable (fun z : ℂ => ENNReal.ofReal (radialWeight p (‖z‖^2))) :=
    ((weight_meas p).comp (by fun_prop : Measurable (fun z : ℂ => ‖z‖^2))).ennreal_ofReal
  unfold bergman
  rw [integral_withDensity_eq_integral_toReal_smul m
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  calc
    _ = ∫ z, f (1-‖z‖^2) ∂diskArea := by
      apply integral_congr_ae
      unfold diskArea
      filter_upwards [ae_restrict_mem Metric.isClosed_closedBall.measurableSet] with z hz
      rw [Metric.mem_closedBall, dist_zero_right] at hz
      have hw : 0 ≤ radialWeight p (‖z‖^2) := mul_nonneg (div_nonneg ha.le Real.pi_pos.le)
        (Real.rpow_nonneg (by nlinarith [norm_nonneg z]) _)
      rw [smul_eq_mul, ENNReal.toReal_ofReal hw]
      rfl
    _ = π * ∫ u in Ioc (0:ℝ) 1, f u := disk_flip f mf
    _ = π * ∫ u in Ioc (0:ℝ) 1,
          (p/(p-1)/π) * ((p-1)*u^(p-1-1) * Real.log (u^(p-1))) := by
      congr 1
      apply setIntegral_congr_fun measurableSet_Ioc
      intro u hu
      unfold f
      dsimp only
      rw [Real.log_rpow hu.1, Real.log_rpow hu.1, show p-1-1 = p-2 by ring]
      field_simp
      ring
    _ = _ := by
      rw [integral_const_mul, unit_log_rpow ha]
      field_simp
      ring

theorem disk_tail_value {p : ℝ} (hp : 1 < p) {x : ℝ} (hx : x ∈ Set.Ioc (0:ℝ) 1) :
    (∫ z, (if x < diskV p z then tauWeight z else 0) ∂diskArea) = x^(-(1/p))-1 := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  let a := x^(1/p)
  have ha : 0 < a := Real.rpow_pos_of_pos hx.1 _
  have hb : a ≤ 1 := Real.rpow_le_one hx.1.le hx.2 (by positivity)
  let f := fun u : ℝ => if x < u^p then (1/π)/u^2 else 0
  have mf : Measurable f := by
    unfold f
    apply Measurable.ite (measurableSet_lt measurable_const (by fun_prop)) (by fun_prop)
      measurable_const
  have hs : Ioc (0:ℝ) 1 ∩ Ioi a = Ioc a 1 := by
    ext u
    exact ⟨fun h => ⟨h.2,h.1.2⟩, fun h => ⟨⟨ha.trans h.1,h.2⟩,h.1⟩⟩
  change (∫ z, f (1-‖z‖^2) ∂diskArea) = _
  rw [disk_flip f mf]
  calc
    _ = π * ∫ u in Ioc (0:ℝ) 1, (Ioi a).indicator
        (fun u : ℝ => (1/π) * u^(-2 : ℤ)) u := by
      congr 1
      apply setIntegral_congr_fun measurableSet_Ioc
      intro u hu
      have hiff : a < u ↔ x < u^p := by
        unfold a
        rw [one_div]
        exact Real.rpow_inv_lt_iff_of_pos hx.1.le hu.1.le hp0
      simp only [f, Set.indicator, Set.mem_Ioi, hiff, zpow_neg, zpow_ofNat, div_eq_mul_inv]
    _ = a⁻¹ - 1 := by
      rw [setIntegral_indicator measurableSet_Ioi, hs, integral_const_mul,
        ← intervalIntegral.integral_of_le hb,
        integral_zpow (Or.inr ⟨by norm_num, not_mem_uIcc_of_lt ha zero_lt_one⟩)]
      norm_num
      field_simp
      ring
    _ = _ := by rw [Real.rpow_neg hx.1.le]

#print axioms disk_flip
#print axioms unit_log_rpow
#print axioms disk_log_value
#print axioms disk_tail_value
end Helson
