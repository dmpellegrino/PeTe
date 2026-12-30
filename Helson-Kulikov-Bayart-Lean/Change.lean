import Area

noncomputable section
namespace Helson
open MeasureTheory Set
open scoped Real ComplexConjugate

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem bergman_integral {p : ℝ} (hp : 1 < p) (F : ℂ → E) :
    (∫ z, F z ∂bergman p) = ∫ z, radialWeight p (‖z‖^2) • F z ∂diskArea := by
  have m : Measurable (fun z : ℂ => ENNReal.ofReal (radialWeight p (‖z‖^2))) :=
    ((weight_meas p).comp (by fun_prop : Measurable (fun z : ℂ => ‖z‖^2))).ennreal_ofReal
  unfold bergman
  rw [integral_withDensity_eq_integral_toReal_smul m
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  unfold diskArea
  filter_upwards [ae_restrict_mem Metric.isClosed_closedBall.measurableSet] with z hz
  rw [Metric.mem_closedBall, dist_zero_right] at hz
  have ha : 0 ≤ 1 - ‖z‖^2 := by nlinarith [norm_nonneg z]
  have hn : 0 ≤ radialWeight p (‖z‖^2) :=
    mul_nonneg (div_nonneg (sub_nonneg.mpr hp.le) Real.pi_pos.le) (Real.rpow_nonneg ha _)
  rw [ENNReal.toReal_ofReal hn]

theorem radial_jacobian (p t u J : ℝ) (ht : t ≤ 1) (hj : 0 < J)
    (he : 1-u = J*(1-t)) :
    J^2 * radialWeight p u = radialWeight p t * J^p := by
  unfold radialWeight
  rw [he, Real.mul_rpow hj.le (sub_nonneg.mpr ht), Real.rpow_sub hj, Real.rpow_two]
  field_simp
  ring

def recentered (p : ℝ) (g : ℂ → ℝ) (w z : ℂ) : ℝ :=
  (jac w z)^p * g (phi w z)

def errorL1 (p : ℝ) (g : ℂ → ℝ) (w : ℂ) : ℝ :=
  ∫ z, |recentered p g w z - 1| ∂bergman p

theorem recentered_meas (p : ℝ) {g : ℂ → ℝ} (mg : Measurable g) (w : ℂ) :
    Measurable (recentered p g w) := by
  unfold recentered jac phi
  fun_prop

theorem recentered_nonneg (p : ℝ) {g : ℂ → ℝ} (hg : ∀ z, 0 ≤ g z)
    {w : ℂ} (hw : ‖w‖ < 1) (z : ℂ) : 0 ≤ recentered p g w z :=
  mul_nonneg (Real.rpow_nonneg (div_nonneg (by nlinarith [norm_nonneg w]) (sq_nonneg _)) _) (hg _)

theorem phi_bergman {p : ℝ} (hp : 1 < p) {w : ℂ} (hw : ‖w‖ < 1) (F : ℂ → E) :
    (∫ z, F z ∂bergman p) = ∫ z, (jac w z ^ p : ℝ) • F (phi w z) ∂bergman p := by
  rw [bergman_integral hp, bergman_integral hp, phi_area hw]
  apply integral_congr_ae
  unfold diskArea
  filter_upwards [ae_restrict_mem Metric.isClosed_closedBall.measurableSet] with z hz
  rw [Metric.mem_closedBall, dist_zero_right] at hz
  rw [smul_smul, smul_smul, radial_jacobian p _ _ _ (by nlinarith [norm_nonneg z])
    (jac_pos hw hz) (phi_balance hw hz)]

theorem recentered_integral {p : ℝ} (hp : 1 < p) (g : ℂ → ℝ) {w : ℂ} (hw : ‖w‖ < 1)
    (F : ℂ → E) :
    (∫ z, g z • F z ∂bergman p) = ∫ z, recentered p g w z • F (phi w z) ∂bergman p := by
  rw [phi_bergman hp hw]
  simp only [smul_smul, recentered]

theorem recentered_mass {p : ℝ} (hp : 1 < p) (g : ℂ → ℝ) {w : ℂ} (hw : ‖w‖ < 1)
    (ng : ∫ z, g z ∂bergman p = 1) : (∫ z, recentered p g w z ∂bergman p) = 1 := by
  rw [phi_bergman hp hw] at ng
  exact ng

theorem recentered_zero (p : ℝ) (g : ℂ → ℝ) (w : ℂ) :
    recentered p g w 0 = (1-‖w‖^2)^p * g w := by
  simp [recentered, jac, phi]
#print axioms bergman_integral
#print axioms radial_jacobian
#print axioms recentered_meas
#print axioms recentered_nonneg
#print axioms phi_bergman
#print axioms recentered_integral
#print axioms recentered_mass
#print axioms recentered_zero
end Helson
