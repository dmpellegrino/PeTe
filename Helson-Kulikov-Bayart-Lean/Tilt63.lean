import Averaged62
noncomputable section
namespace Helson
open MeasureTheory Real Set
variable {n : ℕ} {b p : ℝ}

def tilt63 (b p : ℝ) (y : Fin n → ℂ) :=
  ∏ j, ((p-1)/(b-1) * (1-‖y j‖^2)^(p-b))

def tiltOne63 (b p : ℝ) (z : ℂ) := (p-1)/(b-1) * (1-‖z‖^2)^(p-b)

theorem tilt_one63 (hb : 1 < b) (hp : 1 < p) (f : ℂ → ℝ) :
    (∫ z, f z ∂bergman p) = ∫ z, tiltOne63 b p z * f z ∂bergman b := by
  rw [bergman_integral hp,bergman_integral hb]
  apply integral_congr_ae
  rw [diskArea_open]
  filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with z hz
  rw [Metric.mem_ball,dist_zero_right] at hz
  have h : 0 < 1-‖z‖^2 := by nlinarith [norm_nonneg z]
  have e : (1-‖z‖^2)^(p-2) = (1-‖z‖^2)^(b-2)*(1-‖z‖^2)^(p-b) := by
    rw [← Real.rpow_add h]; ring_nf
  simp only [smul_eq_mul,radialWeight,tiltOne63,e]
  field_simp [(sub_pos.mpr hb).ne']
  ring

theorem tilt_set63 (hb : 1 < b) (hp : 1 < p) {s : Set ℂ} (hs : MeasurableSet s) :
    (∫ z, s.indicator (tiltOne63 b p) z ∂bergman b) = (bergman p).real s := by
  have h := tilt_one63 hb hp (s.indicator (fun _ => (1:ℝ)))
  rw [integral_indicator hs,setIntegral_const,smul_eq_mul,mul_one] at h
  refine (integral_congr_ae ?_).trans h.symm
  filter_upwards with z
  by_cases hz : z ∈ s <;> simp [hz]

theorem tilt_measure63 (n : ℕ) (hb : 1 < b) (hp : 1 < p) :
    bergmanLaw n p = (bergmanLaw n b).withDensity (fun y => ENNReal.ofReal (tilt63 b p y)) := by
  letI := bergman_probability hp
  letI := bergman_probability hb
  have it : Integrable (tilt63 b p) (bergmanLaw n b) := by
    have h := tensor_mass (n := n) hb (fun _ => tiltOne63 b p) (by
      intro j
      simpa [measureReal_def] using tilt_set63 hb hp MeasurableSet.univ)
    by_contra he
    exact zero_ne_one ((integral_undef he).symm.trans h)
  refine Measure.pi_eq fun s hs => ?_
  have ms : MeasurableSet (Set.pi univ s) := MeasurableSet.pi Set.countable_univ (fun j _ => hs j)
  have hn : 0 ≤ᵐ[(bergmanLaw n b).restrict (Set.pi univ s)] (tilt63 b p) := by
    filter_upwards [ae_restrict_of_ae (interior_ae n hb)] with y hy
    exact Finset.prod_nonneg fun j _ => mul_nonneg (div_nonneg (sub_nonneg.mpr hp.le)
      (sub_nonneg.mpr hb.le)) (Real.rpow_nonneg (by nlinarith [hy j,norm_nonneg (y j)]) _)
  rw [withDensity_apply _ ms,← ofReal_integral_eq_lintegral_ofReal it.integrableOn hn,
    ← integral_indicator ms]
  have he : (Set.pi univ s).indicator (tilt63 b p) =
      fun y : Fin n → ℂ => ∏ j, (s j).indicator (tiltOne63 b p) (y j) := by
    funext y
    by_cases h : y ∈ Set.pi univ s
    · rw [indicator_of_mem h]
      exact Finset.prod_congr rfl (fun j _ => (indicator_of_mem (h j (mem_univ j)) (tiltOne63 b p)).symm)
    rw [indicator_of_not_mem h]
    simp only [Set.mem_pi,Set.mem_univ,true_implies,not_forall] at h
    obtain ⟨j,hj⟩ := h
    exact (Finset.prod_eq_zero (Finset.mem_univ j) (indicator_of_not_mem hj _)).symm
  rw [he,bergmanLaw]
  simp only []
  rw [product_integral (bergman b) (fun j => (s j).indicator (tiltOne63 b p))]
  simp_rw [fun j => tilt_set63 hb hp (hs j)]
  rw [ENNReal.ofReal_prod_of_nonneg (fun _ _ => measureReal_nonneg)]
  simp [measureReal_def,ENNReal.ofReal_toReal (measure_ne_top _ _)]

theorem tilt_integral63 (hb : 1 < b) (hp : 1 < p) (f : (Fin n → ℂ) → ℝ) :
    (∫ y, f y ∂bergmanLaw n p) = ∫ y, tilt63 b p y * f y ∂bergmanLaw n b := by
  have m : Measurable (tilt63 (n := n) b p) := by unfold tilt63; fun_prop
  rw [tilt_measure63 n hb hp,integral_withDensity_eq_integral_toReal_smul m.ennreal_ofReal
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  filter_upwards [interior_ae n hb] with y hy
  have h : 0 ≤ tilt63 b p y := Finset.prod_nonneg fun j _ =>
    mul_nonneg (div_nonneg (sub_nonneg.mpr hp.le) (sub_nonneg.mpr hb.le))
      (Real.rpow_nonneg (by nlinarith [hy j,norm_nonneg (y j)]) _)
  rw [smul_eq_mul,ENNReal.toReal_ofReal h]

#print axioms tilt_integral63
end Helson
