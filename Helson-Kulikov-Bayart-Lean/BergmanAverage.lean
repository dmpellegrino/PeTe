import RotationReduction
noncomputable section
namespace Helson
open MeasureTheory Real Set
variable {p r : ℝ} {U : ℂ → ℝ}
theorem average_dist (y z : ℂ) : ‖y‖ ≤ ‖z‖ + dist y z := by
  rw [dist_eq_norm]; linarith [(le_abs_self _).trans (abs_norm_sub_norm_le y z)]


theorem average_weight (hp : 1 < p) (hu : p ≤ 2) {z y : ℂ}
    (hz : ‖z‖ ≤ 1-4*r) (hy : dist y z < 2*r) :
    radialWeight p (‖z‖^2) ≤ 2 * radialWeight p (‖y‖^2) := by
  have h1 := average_dist y z
  have h2 := average_dist z y
  rw [dist_comm] at h2
  have h3 : 0 < r := by linarith [dist_nonneg (x := y) (y := z)]
  have hx : 0 < 1-‖y‖^2 := by nlinarith [norm_nonneg y]
  have ht : (1-‖y‖^2)/2 ≤ 1-‖z‖^2 := by
    have h : 2*‖z‖ ≤ 1+‖y‖ := by linarith
    nlinarith [sq_nonneg (1-‖y‖),mul_self_le_mul_self (by positivity) h]
  have h := rpow_le_rpow_of_nonpos (half_pos hx) ht (sub_nonpos.mpr hu)
  rw [div_rpow hx.le (by norm_num),div_eq_mul_inv,← rpow_neg (by norm_num : (0:ℝ) ≤ 2)] at h
  have he := rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) (by linarith : -(p-2) ≤ 1)
  rw [rpow_one] at he
  unfold radialWeight
  rw [mul_left_comm 2,mul_comm 2]
  exact mul_le_mul_of_nonneg_left (h.trans (mul_le_mul_of_nonneg_left he (rpow_nonneg hx.le _)))
    (div_nonneg (sub_nonneg.mpr hp.le) pi_pos.le)

theorem average_ball_eq (U : ℂ → ℝ) {z : ℂ} (hz : ‖z‖ ≤ 1-4*r) (hr : 0 < r) :
    (∫ y in Metric.ball z (2*r), U y) =
    ∫ y, (Metric.ball z (2*r)).indicator U y ∂diskArea := by
  rw [integral_indicator Metric.isOpen_ball.measurableSet,diskArea,Measure.restrict_restrict
    Metric.isOpen_ball.measurableSet,inter_eq_self_of_subset_left]
  intro y hy
  rw [Metric.mem_ball] at hy
  rw [Metric.mem_closedBall,dist_zero_right]
  linarith [average_dist y z]

theorem average_prod {μ : Measure ℂ} [IsFiniteMeasure μ] (r : ℝ) (hi : Integrable U diskArea) :
    Integrable (fun q : ℂ × ℂ => (Metric.ball q.1 (2*r)).indicator U q.2) (μ.prod diskArea) := by
  letI : IsFiniteMeasure diskArea := isFiniteMeasure_restrict.mpr measure_closedBall_lt_top.ne
  have h := ((integrable_const (μ := μ) (1:ℝ)).mul_prod hi).indicator
    (show MeasurableSet {q : ℂ × ℂ | dist q.2 q.1 < 2*r} from
      measurableSet_lt (by fun_prop) measurable_const)
  simpa only [indicator,mem_setOf_eq,Metric.mem_ball,one_mul] using h

set_option maxHeartbeats 800000 in
theorem bergman_average_int (hp : 1 < p) (_hu : p ≤ 2) (hr : 0 < r)
    (cu : ContinuousOn U (Metric.closedBall 0 1)) (_nu : ∀ z, 0 ≤ U z) :
    IntegrableOn (fun z => ∫ y in Metric.ball z (2*r), U y) {z : ℂ | ‖z‖ ≤ 1-4*r} (bergman p) := by
  letI := bergman_probability hp
  letI : IsFiniteMeasure diskArea := isFiniteMeasure_restrict.mpr measure_closedBall_lt_top.ne
  have hi : Integrable U diskArea := cu.integrableOn_compact (isCompact_closedBall _ _)
  unfold IntegrableOn
  apply ((average_prod (μ := bergman p) r hi).integral_prod_left.integrableOn (s := {z : ℂ | ‖z‖ ≤ 1-4*r})).congr
  filter_upwards [ae_restrict_mem (show MeasurableSet {z : ℂ | ‖z‖ ≤ 1-4*r} from measurableSet_le measurable_norm measurable_const)] with z hz
  exact (average_ball_eq U hz hr).symm

theorem average_weighted_int (hp : 1 < p) (cu : ContinuousOn U (Metric.closedBall 0 1)) :
    Integrable (fun y => radialWeight p (‖y‖^2) * U y) diskArea := by
  have hi := disk_cont_integrable hp cu
  have m : Measurable (fun z : ℂ => ENNReal.ofReal (radialWeight p (‖z‖^2))) :=
    ((weight_meas p).comp (by fun_prop : Measurable (fun z : ℂ => ‖z‖^2))).ennreal_ofReal
  unfold bergman at hi
  rw [integrable_withDensity_iff_integrable_smul' m
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)] at hi
  apply hi.congr
  rw [diskArea_open]
  filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with z hz
  rw [Metric.mem_ball,dist_zero_right] at hz
  have hw : 0 ≤ radialWeight p (‖z‖^2) :=
    mul_nonneg (div_nonneg (sub_nonneg.mpr hp.le) pi_pos.le)
      (rpow_nonneg (by nlinarith [norm_nonneg z]) _)
  rw [smul_eq_mul,ENNReal.toReal_ofReal hw]

set_option maxHeartbeats 1000000 in
theorem bergman_average (hp : 1 < p) (hu : p ≤ 2) (hr : 0 < r)
    (cu : ContinuousOn U (Metric.closedBall 0 1)) (nu : ∀ z, 0 ≤ U z) :
    (∫ z in {z : ℂ | ‖z‖ ≤ 1-4*r}, (∫ y in Metric.ball z (2*r), U y) ∂bergman p) ≤
      8*π*r^2 * ∫ y, U y ∂bergman p := by
  letI : IsFiniteMeasure diskArea := isFiniteMeasure_restrict.mpr measure_closedBall_lt_top.ne
  let W := fun y : ℂ => radialWeight p (‖y‖^2) * U y
  let S := {z : ℂ | ‖z‖ ≤ 1-4*r}
  have ms : MeasurableSet S := measurableSet_le measurable_norm measurable_const
  have nw (z : ℂ) (hz : ‖z‖ ≤ 1) : 0 ≤ radialWeight p (‖z‖^2) :=
    mul_nonneg (div_nonneg (sub_nonneg.mpr hp.le) pi_pos.le)
      (rpow_nonneg (by nlinarith [norm_nonneg z]) _)
  have hdisk : ∀ᵐ z ∂diskArea, z ∈ Metric.closedBall (0:ℂ) 1 := ae_restrict_mem Metric.isClosed_closedBall.measurableSet
  have iw : Integrable W diskArea := average_weighted_int hp cu
  let F := fun z y : ℂ => (Metric.ball z (2*r)).indicator W y
  have hi : Integrable (Function.uncurry F) (diskArea.prod diskArea) := average_prod r iw
  rw [← integral_indicator ms,bergman_integral hp,bergman_integral hp]
  simp only [smul_eq_mul]
  refine (integral_mono_of_nonneg ?_ (hi.integral_prod_left.const_mul 2) ?_).trans ?_
  · filter_upwards [hdisk] with z hz
    rw [Metric.mem_closedBall,dist_zero_right] at hz
    exact mul_nonneg (nw z hz) (indicator_nonneg (fun _ _ => integral_nonneg nu) _)
  · filter_upwards with z
    change radialWeight p (‖z‖^2) * S.indicator _ z ≤ 2 * ∫ y, F z y ∂diskArea
    rw [← integral_const_mul]
    by_cases hz : z ∈ S
    · rw [indicator_of_mem hz,average_ball_eq U hz hr,← integral_const_mul]
      refine integral_mono_of_nonneg ?_ ((iw.indicator Metric.isOpen_ball.measurableSet).const_mul 2) ?_
      · have h : ‖z‖ ≤ 1-4*r := hz
        exact Filter.Eventually.of_forall fun y => mul_nonneg (nw z (by linarith))
          (indicator_nonneg (fun x _ => nu x) y)
      · filter_upwards with y
        unfold F
        by_cases hy : y ∈ Metric.ball z (2*r)
        · rw [indicator_of_mem hy,indicator_of_mem hy]
          unfold W
          rw [← mul_assoc]
          exact mul_le_mul_of_nonneg_right (average_weight hp hu hz hy) (nu y)
        rw [indicator_of_not_mem hy,indicator_of_not_mem hy,mul_zero,mul_zero]
    rw [indicator_of_not_mem hz,mul_zero]
    apply integral_nonneg_of_ae
    filter_upwards [hdisk] with y hy
    rw [Metric.mem_closedBall,dist_zero_right] at hy
    unfold F
    by_cases h : y ∈ Metric.ball z (2*r)
    · rw [indicator_of_mem h]
      exact mul_nonneg (by norm_num) (mul_nonneg (nw y hy) (nu y))
    simp [h]
  · change (∫ z, 2*(∫ y, F z y ∂diskArea) ∂diskArea) ≤ _
    rw [integral_const_mul,integral_integral_swap (f := F) hi]
    have he (y : ℂ) : (∫ z, F z y ∂diskArea) = diskArea.real (Metric.ball y (2*r)) * W y := by
      have eq : (fun z => F z y) = (Metric.ball y (2*r)).indicator (fun _ => W y) := by
        funext z
        simp only [F,indicator,Metric.mem_ball,dist_comm y z]
      rw [eq,integral_indicator Metric.isOpen_ball.measurableSet,setIntegral_const,smul_eq_mul]
    simp_rw [he]
    have hh : (∫ y, diskArea.real (Metric.ball y (2*r)) * W y ∂diskArea) ≤
        4*π*r^2 * ∫ y, W y ∂diskArea := by
      rw [← integral_const_mul]
      refine integral_mono_of_nonneg ?_ (iw.const_mul _) ?_
      · filter_upwards [hdisk] with y hy
        rw [Metric.mem_closedBall,dist_zero_right] at hy
        exact mul_nonneg measureReal_nonneg (mul_nonneg (nw y hy) (nu y))
      · filter_upwards [hdisk] with y hy
        rw [Metric.mem_closedBall,dist_zero_right] at hy
        apply mul_le_mul_of_nonneg_right _ (mul_nonneg (nw y hy) (nu y))
        unfold diskArea Measure.real
        apply le_trans (ENNReal.toReal_mono (show volume (Metric.ball y (2*r)) < ⊤ from measure_ball_lt_top).ne (Measure.restrict_le_self _))
        rw [Complex.volume_ball,ENNReal.toReal_mul,ENNReal.toReal_pow,ENNReal.toReal_ofReal (by positivity),
          ENNReal.coe_toReal,NNReal.coe_real_pi]
        ring_nf <;> exact le_rfl
    exact (mul_le_mul_of_nonneg_left hh (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by unfold W; ring)

#print axioms bergman_average
#print axioms bergman_average_int
end Helson
