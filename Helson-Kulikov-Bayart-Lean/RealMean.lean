import WeightedMean

noncomputable section
namespace Helson
open MeasureTheory

variable {p : ℝ} {z : ℂ}

theorem disk_cont_integrable {E : Type*} [NormedAddCommGroup E] (hp : 1 < p)
    {f : ℂ → E} (cf : ContinuousOn f (Metric.closedBall 0 1)) : Integrable f (bergman p) := by
  letI := bergman_probability hp
  have hd : ∀ᵐ x ∂bergman p, x ∈ Metric.closedBall (0 : ℂ) 1 := by
    filter_upwards [disk_ae p] with x hx
    rwa [Metric.mem_closedBall, dist_zero_right]
  rw [← Measure.restrict_eq_self_of_ae_mem hd]
  exact cf.integrableOn_compact (isCompact_closedBall _ _)

theorem jac_continuous (hp : 1 < p) (hz : ‖z‖ < 1) :
    ContinuousOn (fun x => jac (-z) x ^ p) (Metric.closedBall 0 1) := by
  intro x hx
  rw [Metric.mem_closedBall, dist_zero_right] at hx
  have hd := phi_denom (show ‖-z‖ < 1 by rwa [norm_neg]) hx
  have hj : ContinuousAt (jac (-z)) x := by
    unfold jac
    apply ContinuousAt.div (by fun_prop) (by fun_prop)
    exact pow_ne_zero _ (norm_ne_zero_iff.mpr hd)
  exact (hj.rpow_const (Or.inr (zero_le_one.trans hp.le))).continuousWithinAt

theorem disk_real_mean (hp : 1 < p) {A : ℂ → ℂ}
    (dA : DifferentiableOn ℂ A (Metric.closedBall 0 1)) :
    (∫ x, (A x).re ∂bergman p) = (A 0).re := by
  have h := integral_re (disk_cont_integrable hp dA.continuousOn)
  rw [disk_mean hp A dA] at h
  exact h

theorem jac_real_mean (hp : 1 < p) (hz : ‖z‖ < 1) {A : ℂ → ℂ}
    (dA : DifferentiableOn ℂ A (Metric.closedBall 0 1)) :
    (∫ x, jac (-z) x ^ p * (A x).re ∂bergman p) = (A z).re := by
  have hi : Integrable (fun x => (jac (-z) x ^ p : ℝ) • A x) (bergman p) :=
    disk_cont_integrable hp ((jac_continuous hp hz).smul dA.continuousOn)
  have h := integral_re hi
  rw [weighted_mean hp hz A dA] at h
  change (∫ x, ((jac (-z) x ^ p : ℝ) • A x).re ∂bergman p) = (A z).re at h
  simpa only [Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero] using h

#print axioms disk_cont_integrable
#print axioms jac_continuous
#print axioms disk_real_mean
#print axioms jac_real_mean
end Helson
