import HarmonicReal
import LaplacePositive

noncomputable section
namespace Helson
open Complex Filter Topology

/-- A norming functional at a point gives a harmonic minorant for log f locally. -/
theorem log_lap_of_witness {f : ℂ → ℝ} {z : ℂ} {κ : ℝ}
    (cf : ContDiffAt ℝ 2 f z) (fp : ∀ w, 0 < f w)
    {H : ℂ → ℂ} (dh : Differentiable ℂ H) (he : H z = (f z : ℂ))
    (hb : ∀ w, ‖H w‖^κ ≤ (f z)^(κ-1) * f w) :
    0 ≤ planeLap (fun w => Real.log (f w)) z := by
  let G := fun w => (κ : ℂ) * Complex.log (H w) - (((κ-1) * Real.log (f z) : ℝ) : ℂ)
  have hz : H z ∈ slitPlane := by rw [he, ofReal_mem_slitPlane]; exact fp z
  have ag : AnalyticAt ℂ G z :=
    (analyticAt_const.mul ((dh.analyticAt z).clog hz)).sub analyticAt_const
  have ge (w : ℂ) : (G w).re = κ * Real.log ‖H w‖ - (κ-1) * Real.log (f z) := by
    simp [G, Complex.mul_re, Complex.log_re]
  have heq : (G z).re = Real.log (f z) := by
    rw [ge, he, Complex.norm_real, Real.norm_of_nonneg (fp z).le]
    ring
  have hn : 0 < ‖H z‖ := by
    rw [he, Complex.norm_real, Real.norm_of_nonneg (fp z).le]
    exact fp z
  have hm : IsLocalMin (fun w => Real.log (f w) - (G w).re) z := by
    filter_upwards [dh.continuous.norm.continuousAt.eventually (lt_mem_nhds hn)] with w hw
    have h := Real.log_le_log (Real.rpow_pos_of_pos hw κ) (hb w)
    rw [Real.log_rpow hw, Real.log_mul (Real.rpow_pos_of_pos (fp z) _).ne' (fp w).ne',
      Real.log_rpow (fp z)] at h
    rw [heq, ge]
    linarith
  have cf' := cf.log (fp z).ne'
  have h := planeLap_min (cf'.sub (analytic_real_C2 ag)) hm
  rw [planeLap_sub cf' (analytic_real_C2 ag), harmonic_real ag, sub_zero] at h
  exact h

#print axioms log_lap_of_witness
end Helson
