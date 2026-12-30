import LayerMass
import EntIntegrable
import LogWeight
import ProductLog

noncomputable section
namespace Helson
open MeasureTheory
open scoped Real

theorem tau_of_bergman {p : ℝ} (hp : 1 < p) (F G : ℂ → ℝ)
    (iF : Integrable F (bergman p)) (h : ∀ z, G z = diskV p z * F z) :
    Integrable (fun z => G z * tauWeight z) diskArea ∧
      (p-1) * (∫ z, G z * tauWeight z ∂diskArea) = ∫ z, F z ∂bergman p := by
  have m : Measurable (fun z : ℂ => ENNReal.ofReal (radialWeight p (‖z‖^2))) :=
    ((weight_meas p).comp (by fun_prop : Measurable (fun z : ℂ => ‖z‖^2))).ennreal_ofReal
  have he : (fun z : ℂ => (ENNReal.ofReal (radialWeight p (‖z‖^2))).toReal • F z)
      =ᵐ[diskArea] (fun z => (p-1) * (G z * tauWeight z)) := by
    rw [diskArea_open]
    filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with z hz
    rw [Metric.mem_ball, dist_zero_right] at hz
    have hx : 0 < 1-‖z‖^2 := by nlinarith [norm_nonneg z]
    have hw : 0 ≤ radialWeight p (‖z‖^2) :=
      mul_nonneg (div_nonneg (sub_nonneg.mpr hp.le) Real.pi_pos.le) (Real.rpow_nonneg hx.le _)
    rw [smul_eq_mul, ENNReal.toReal_ofReal hw, h, radialWeight, diskV, tauWeight,
      Real.rpow_sub hx, Real.rpow_two]
    ring
  unfold bergman at iF ⊢
  rw [integrable_withDensity_iff_integrable_smul' m
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)] at iF
  refine ⟨?_, ?_⟩
  · exact (integrable_const_mul_iff (isUnit_iff_ne_zero.mpr (sub_pos.mpr hp).ne') _).mp
      (iF.congr he)
  rw [integral_withDensity_eq_integral_toReal_smul m
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top), ← integral_const_mul]
  exact integral_congr_ae he.symm

theorem layer_bergman {p : ℝ} (hp : 1 < p) {g : ℂ → ℝ} (mg : Measurable g)
    (hg : ∀ z, 0 ≤ g z) (bg : ∃ M : ℝ, ∀ᵐ z ∂bergman p, g z ≤ M)
    (ng : ∫ z, g z ∂bergman p = 1) :
    let u := fun z => diskV p z * g z
    Integrable (fun z => u z * tauWeight z) diskArea ∧
    Integrable (fun z => (u z * Real.log (u z)) * tauWeight z) diskArea ∧
    (p-1) * (∫ z, u z * tauWeight z ∂diskArea) = 1 ∧
    (p-1) * (∫ z, (u z * Real.log (u z)) * tauWeight z ∂diskArea) =
      (∫ z, ent (g z) (diskV p z) ∂bergman p) := by
  letI := bergman_probability hp
  intro u
  have ig : Integrable g (bergman p) := by
    by_contra hn
    rw [integral_undef hn] at ng
    norm_num at ng
  have ie := ent_integrable mg hg bg (disk_log_integrable hp)
    ((disk_interior hp).mono fun _ => diskV_pos p)
  obtain ⟨iu, hu⟩ := tau_of_bergman hp g u ig (fun _ => rfl)
  obtain ⟨il, hl⟩ := tau_of_bergman hp _ (fun z => u z * Real.log (u z)) ie (by
    intro z
    dsimp only [u, ent]
    rw [mul_comm (g z) (diskV p z), mul_assoc])
  exact ⟨iu, il, hu.trans ng, hl⟩

#print axioms tau_of_bergman
#print axioms layer_bergman
end Helson
