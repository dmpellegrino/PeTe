import WeightDeriv
import HarmonicReal
import CubicCut

noncomputable section
namespace Helson
open Complex Filter Topology
open scoped Real

theorem diskLog_C2 (p : ℝ) {z : ℂ} (hz : ‖z‖ < 1) :
    ContDiffAt ℝ 2 (fun w => p * Real.log (diskBase w)) z :=
  contDiffAt_const.mul (diskBase_C2.contDiffAt.log (diskBase_pos hz).ne')

theorem diskLog_lap (p : ℝ) {z : ℂ} (hz : ‖z‖ < 1) :
    planeLap (fun w => p * Real.log (diskBase w)) z = -(4*π*p) * tauWeight z := by
  have h := diskBase_pos hz
  rw [planeLap, plane_second (diskLog_C2 p hz), plane_second (diskLog_C2 p hz),
    disk_log_second_dir p h, disk_log_second_dir p h]
  simp only [one_re, one_im, I_re, I_im, zero_mul, mul_zero, one_mul, mul_one,
    zero_add, add_zero]
  change _ = -(4*π*p) * ((1/π)/(diskBase z)^2)
  have hd : diskBase z = 1 - (z.re*z.re + z.im*z.im) := by
    rw [diskBase, Complex.sq_norm, normSq_apply]
  have hπ := Real.pi_pos
  field_simp
  rw [hd]
  ring

#print axioms diskLog_C2
#print axioms diskLog_lap
end Helson
