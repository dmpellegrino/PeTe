import BandFlux
import SmoothWitness
import SmoothC2
import LogBarrier
import WeightLap

noncomputable section
namespace Helson
open MeasureTheory Filter Topology MvPolynomial
open scoped Real

variable {n : ℕ} {p κ ρ : ℝ}

theorem smooth_pos (hp : 1 < p) (hk : 1 < κ) (hr : 0 < ρ)
    (P : MvPolynomial (Fin n) ℂ) (j : Fin n) (z : ℂ) :
    0 < smoothMarginal p κ ρ P j z := by
  letI := bergman_law_probability n hp
  let A := fun y : Fin n → ℂ => eval (Function.update y j z) P
  have cA : Continuous A := P.continuous_eval.comp (continuous_id.update j continuous_const)
  have hc : Continuous (fun y => (‖A y‖^2+ρ)^(κ/2)) :=
    ((cA.norm.pow 2).add continuous_const).rpow_const (fun _ => Or.inr (by linarith))
  have h := integral_mono (integrable_const (ρ^(κ/2))) (joint_cont_integrable hp hc)
    (fun y => Real.rpow_le_rpow hr.le (le_add_of_nonneg_left (sq_nonneg ‖A y‖))
      (by linarith : 0 ≤ κ/2))
  rw [integral_const, measureReal_def, measure_univ, ENNReal.toReal_one, one_smul] at h
  exact (Real.rpow_pos_of_pos hr _).trans_le h

theorem smooth_log_subharmonic (hp : 1 < p) (hk : 1 < κ) (hr : 0 < ρ)
    (P : MvPolynomial (Fin n) ℂ) (j : Fin n) (z : ℂ) :
    0 ≤ planeLap (fun w => Real.log (smoothMarginal p κ ρ P j w)) z := by
  obtain ⟨H,dh,he,hb⟩ := smooth_witness hp hk hr P j z
  exact log_lap_of_witness (smooth_C2 hp hr P j).contDiffAt (smooth_pos hp hk hr P j)
    dh he hb

theorem potential_from_laplacian (hp : 1 < p) {f : ℂ → ℝ}
    (cf : ContDiff ℝ 2 f) (hf : ∀ w, 0 < f w)
    (hl : ∀ w, 0 ≤ planeLap (fun z => Real.log (f z)) w) :
    DiskPotential p (fun z => diskV p z * f z) := by
  have he {z : ℂ} (hz : ‖z‖ < 1) :
      (fun w => Real.log (diskV p w * f w)) =ᶠ[𝓝 z]
        (fun w => p * Real.log (diskBase w) + Real.log (f w)) := by
    filter_upwards [continuous_norm.continuousAt.eventually (gt_mem_nhds hz)] with w hw
    rw [Real.log_mul (diskV_pos p hw).ne' (hf w).ne', diskV, diskBase, Real.log_rpow (show 0 < 1-‖w‖^2 from diskBase_pos hw)]
  refine ⟨?_,?_,fun z hz => mul_pos (diskV_pos p hz) (hf z),?_,?_⟩
  · exact (diskBase_C2.continuous.rpow_const (fun _ => Or.inr (zero_le_one.trans hp.le))).mul
      cf.continuous
  · intro z hz
    simp [diskV, hz, Real.zero_rpow (by linarith : p ≠ 0)]
  · intro z hz
    exact ((diskLog_C2 p hz).add (cf.contDiffAt.log (hf z).ne')).congr_of_eventuallyEq (he hz)
  · intro z hz
    have h := planeLap_add (diskLog_C2 p hz) (cf.contDiffAt.log (hf z).ne')
    rw [diskLog_lap p hz] at h
    have eq : planeLap (fun w => Real.log (diskV p w * f w)) z =
        planeLap (fun w => p * Real.log (diskBase w) + Real.log (f w)) z := by
      unfold planeLap
      rw [((he hz).fderiv (𝕜 := ℝ)).fderiv_eq]
    rw [eq, h]
    exact le_add_of_nonneg_right (hl z)

theorem smooth_potential (hp : 1 < p) (hk : 1 < κ) (hr : 0 < ρ)
    (P : MvPolynomial (Fin n) ℂ) (j : Fin n) :
    DiskPotential p (fun z => diskV p z * smoothMarginal p κ ρ P j z) :=
  potential_from_laplacian hp (smooth_C2 hp hr P j) (smooth_pos hp hk hr P j)
    (smooth_log_subharmonic hp hk hr P j)

#print axioms smooth_pos
#print axioms smooth_log_subharmonic
#print axioms potential_from_laplacian
#print axioms smooth_potential
end Helson
